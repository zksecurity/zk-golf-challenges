import Solution.BabyJubJubScalarMulFixedBaseBLS12381.DivWitness

/-! Circuit primitives for BN254 arithmetic in the BLS12-381 scalar field and the
double-and-add schedule, written once over an `Arithmetic` record so that the field model
and the circuit share it. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr

/-- Split a canonical value into four 64-bit limbs. The high two bits are zero. -/
def unpack (x : Wire) : Circuit Host Word := do
  let bits ← Gadgets.toBits 254 (by decide) x
  return Vector.ofFn fun k =>
    Fin.foldl 64 (fun sum j =>
      sum + constWire (2 ^ j.val) * (bits[64 * k.val + j.val]?).getD 0) 0

/-- Check the nonnegative distance to the reduction threshold. An incorrect
carry wraps this distance past 2^254 in the host field. -/
def add (x y : Wire) : Circuit Host Wire := do
  let sum := x + y
  let qw := constWire q
  let carry ← Circuit.witnessField (.ite (.flt (.expr sum) (.expr qw)) (.const 0) (.const 1))
  carry * (carry - 1) === 0
  let low := constWire (q - 1) - sum
  let high := sum - qw
  let distance ← Circuit.witnessField (.expr (low + carry * (high - low)))
  carry * (high - low) === distance - low
  let _ ← Gadgets.toBits 254 (by decide) distance
  return sum - carry * qw

/-- The mirror of `add`: the borrow is checked by the same wrapped distance. -/
def sub (x y : Wire) : Circuit Host Wire := do
  let borrow ← Circuit.witnessField (.ite (.flt (.expr x) (.expr y)) (.const 1) (.const 0))
  borrow * (borrow - 1) === 0
  let low := x - y
  let high := y - x - constWire 1
  let distance ← Circuit.witnessField (.expr (low + borrow * (high - low)))
  borrow * (high - low) === distance - low
  let _ ← Gadgets.toBits 254 (by decide) distance
  return x - y + borrow * constWire q

/-- Generic integer multiplication against the constant limbs of `q`; the remainder is
already canonical limbs, so it is returned as is. -/
def mul (x y : Word) : Circuit Host Word :=
  subcircuit (MulMod.circuit params) ⟨x, y, constWord q⟩

/-- A witnessed mux, so that the output stays affine. -/
def muxLimb (b s t : Wire) : Circuit Host Wire := do
  let o ← Circuit.witnessField (.ite (.feq (.expr b) (.const 1)) (.expr s) (.expr t))
  b * (s - t) === o - t
  return o

def select (b : Wire) (s t : Word) : Circuit Host Word := do
  let o0 ← muxLimb b s[0] t[0]
  let o1 ← muxLimb b s[1] t[1]
  let o2 ← muxLimb b s[2] t[2]
  let o3 ← muxLimb b s[3] t[3]
  return #v[o0, o1, o2, o3]

/-- One exactly when the input is zero. -/
def isZero (x : Wire) : Circuit Host Wire := do
  let inv ← Circuit.witnessField (.ite (.feq (.expr x) (.const 0)) (.const 0) (.inv (.expr x)))
  let z ← Circuit.witnessField (.expr (1 - x * inv))
  x * inv === 1 - z
  x * z === 0
  return z

/-- The coefficients of `k·q + r`: `r` lands on the low four. -/
def sumLow (Sqn : Vector Wire 7) (r : Word) : Vector Wire 7 :=
  Vector.mapFinRange 7 fun k => if h : k.val < 4 then Sqn[k.val] + r[k.val] else Sqn[k.val]

theorem sumLow_low (Sqn : Vector Wire 7) (r : Word) (k : Fin 4) :
    (sumLow Sqn r)[k.val] = Sqn[k.val] + r[k.val] := by
  simp only [sumLow, Vector.getElem_mapFinRange, k.isLt, dite_true]

theorem sumLow_high (Sqn : Vector Wire 7) (r : Word) (k : ℕ) (hk : k < 7) (h4 : 4 ≤ k) :
    (sumLow Sqn r)[k] = Sqn[k] := by
  simp only [sumLow, Vector.getElem_mapFinRange]
  rw [dif_neg (by omega)]

/-- The carry check's inputs evaluate componentwise; `Coeffs` keeps `simp` from seeing it. -/
theorem eval_eqInputs (env : Environment Host) (lhs rhs : Vector Wire 7) :
    ProvableStruct.eval env ({ lhs := lhs, rhs := rhs } : Var (EqViaCarries.Inputs 4) Host) =
      { lhs := lhs.map (Expression.eval env), rhs := rhs.map (Expression.eval env) } := by
  have h : ProvableStruct.eval env ({ lhs := lhs, rhs := rhs } : Var (EqViaCarries.Inputs 4) Host) =
      { lhs := Eval.eval env (lhs : EqViaCarries.Coeffs 4 (Expression Host)),
        rhs := Eval.eval env (rhs : EqViaCarries.Coeffs 4 (Expression Host)) } := rfl
  rw [h]
  simp only [circuit_norm, explicit_provable_type]

/-- `a · b ≡ r (mod q)` for canonical limbs: `MulMod` with the remainder supplied rather
than witnessed, so it needs neither a remainder nor its range checks. -/
def productCheck (a b r : Word) : Circuit Host Unit := do
  let k ← witnessVectorProgram 4 (MulMod.qWitness params.B a b (constWord q))
  assertion (Normalize.circuit params) k
  let Pc ← MulMod.witnessedMul a b
  let Sqn ← MulMod.witnessedMul k (constWord q)
  assertion (EqViaCarries.circuit params) ⟨Pc, sumLow Sqn r⟩

/-- `num · den⁻¹` in `ZMod q`, zero at a zero denominator. A zero denominator is replaced
by one and the numerator by zero, so the check `den · out ≡ num` is always satisfiable and
pins `out` to zero there; the soundness argument needs no curve theory. -/
def div (num den : Wire) : Circuit Host Word := do
  let z ← isZero den
  let numSafe ← Circuit.witnessField (.expr (num - z * num))
  z * num === num - numSafe
  let out ← witnessIR (fields 4) (quotientIR numSafe (den + z))
  assertion (Normalize.circuit params) out
  assertion (LessThan.circuit params) ⟨out, constWord q⟩
  let d ← unpack (den + z)
  let n ← unpack numSafe
  productCheck d out n
  return out

/-- The operations the schedule needs: bits `B`, packed values `W` and limb values `L`. -/
structure Arithmetic (m : Type → Type) (B W L : Type) where
  const : Nat → W
  constLimbs : Nat → L
  pack : L → W
  add : W → W → m W
  sub : W → W → m W
  mul : L → L → m L
  div : W → W → m L
  select : B → L → L → m L

namespace Schedule
variable {m : Type → Type} [Monad m] {B W L : Type} (g : Arithmetic m B W L)

/-- BabyJubJub's complete addition law (`a = 168700`, `d = 168696`). -/
def edwardsAdd (P Q : L × L) : m (L × L) := do
  let beta ← g.mul P.1 Q.2
  let gamma ← g.mul P.2 Q.1
  let xx ← g.mul P.1 Q.1
  let yy ← g.mul P.2 Q.2
  let tau ← g.mul xx yy
  let dtau ← g.mul tau (g.constLimbs 168696)
  let axx ← g.mul xx (g.constLimbs 168700)
  let num1 ← g.add (g.pack beta) (g.pack gamma)
  let den1 ← g.add (g.const 1) (g.pack dtau)
  let num2 ← g.sub (g.pack yy) (g.pack axx)
  let den2 ← g.sub (g.const 1) (g.pack dtau)
  let x ← g.div num1 den1
  let y ← g.div num2 den2
  return (x, y)

/-- `edwardsAdd P P` with the cross product computed once. -/
def edwardsDouble (P : L × L) : m (L × L) := do
  let beta ← g.mul P.1 P.2
  let xx ← g.mul P.1 P.1
  let yy ← g.mul P.2 P.2
  let tau ← g.mul xx yy
  let dtau ← g.mul tau (g.constLimbs 168696)
  let axx ← g.mul xx (g.constLimbs 168700)
  let num1 ← g.add (g.pack beta) (g.pack beta)
  let den1 ← g.add (g.const 1) (g.pack dtau)
  let num2 ← g.sub (g.pack yy) (g.pack axx)
  let den2 ← g.sub (g.const 1) (g.pack dtau)
  let x ← g.div num1 den1
  let y ← g.div num2 den2
  return (x, y)

/-- Always double and add, then keep the sum when the bit is set. -/
def step (P acc : L × L) (b : B) : m (L × L) := do
  let D ← edwardsDouble g acc
  let S ← edwardsAdd g D P
  let x ← g.select b S.1 D.1
  let y ← g.select b S.2 D.2
  return (x, y)

/-- Double-and-add over the bits, most significant first, from the neutral element. -/
def run (bits : List B) (P : L × L) : m (L × L) :=
  bits.foldlM (fun acc b => step g P acc b) (g.constLimbs 0, g.constLimbs 1)

end Schedule

def arithmetic : Arithmetic (Circuit Host) Wire Wire Word :=
  ⟨fun n => constWire (n % q), fun n => constWord (n % q), pack, add, sub, mul, div, select⟩

/-- `[k]P` for a limb point `P` and a packed scalar below `2^254`, as packed coordinates. -/
def scalarMul (k : Wire) (P : Word × Word) : Circuit Host (Wire × Wire) := do
  let bits ← Gadgets.toBits 254 (by decide) k
  let R ← Schedule.run arithmetic bits.toList.reverse P
  return (pack R.1, pack R.2)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
