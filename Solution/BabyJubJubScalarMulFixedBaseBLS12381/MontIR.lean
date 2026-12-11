import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontFermat
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat

/-! CompPoly's eight-limb CIOS multiplication (`MontDefs`) and `MontFermat`'s quotient as
witness-IR programs. Each program follows its function limb for limb, so it computes exactly
the same `UInt64` words, wrapping included, and the vendored `mul_spec` applies unchanged.
Every sum whose low and high halves are both read is bound with `letU`, so it is computed
once. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381
namespace MontIR

open Witgen WitgenNat WitgenBigNat Montgomery.Native64x8 MontFermat

variable {K : Type} [FiniteField K]

/-! ## Words -/

/-- The u64 expression `e` is the word `w env` in every context extending `S`. -/
def EvalsW (S : Array (Step K)) (e : U64Expr K) (w : ProverEnvironment K → UInt64) : Prop :=
  ∀ (env : ProverEnvironment K) (steps : List (Step K)) (i : ℕ), S.toList <+: steps →
    U64Expr.eval { env, locals := evalSteps env steps, idx := i } e = w env

@[inherit_doc Computes]
abbrev ComputesW (S : Array (Step K)) (p : M K (U64Expr K))
    (w : ProverEnvironment K → UInt64) : Prop := Computes EvalsW S p w

theorem EvalsW.mono {S S' : Array (Step K)} {e : U64Expr K} {w}
    (h : EvalsW S e w) (hS : S.toList <+: S'.toList) : EvalsW S' e w :=
  fun env steps i hsteps => h env steps i (hS.trans hsteps)

theorem EvalsW.congr {S : Array (Step K)} {e : U64Expr K} {w w'}
    (h : EvalsW S e w) (hw : ∀ env, w env = w' env) : EvalsW S e w' :=
  fun env steps i hsteps => (h env steps i hsteps).trans (hw env)

theorem EvalsW.const {S : Array (Step K)} (c : UInt64) :
    EvalsW S (.const c) (fun _ => c) := fun _ _ _ _ => rfl

theorem EvalsW.add {S : Array (Step K)} {x y : U64Expr K} {xw yw}
    (hx : EvalsW S x xw) (hy : EvalsW S y yw) :
    EvalsW S (.add x y) (fun env => xw env + yw env) := fun env steps i hs => by
  simp only [U64Expr.eval, hx env steps i hs, hy env steps i hs]

theorem EvalsW.mul {S : Array (Step K)} {x y : U64Expr K} {xw yw}
    (hx : EvalsW S x xw) (hy : EvalsW S y yw) :
    EvalsW S (.mul x y) (fun env => xw env * yw env) := fun env steps i hs => by
  simp only [U64Expr.eval, hx env steps i hs, hy env steps i hs]

theorem EvalsW.land {S : Array (Step K)} {x y : U64Expr K} {xw yw}
    (hx : EvalsW S x xw) (hy : EvalsW S y yw) :
    EvalsW S (.land x y) (fun env => xw env &&& yw env) := fun env steps i hs => by
  simp only [U64Expr.eval, hx env steps i hs, hy env steps i hs]

theorem EvalsW.shiftR {S : Array (Step K)} {x y : U64Expr K} {xw yw}
    (hx : EvalsW S x xw) (hy : EvalsW S y yw) :
    EvalsW S (.shiftR x y) (fun env => xw env >>> yw env) := fun env steps i hs => by
  simp only [U64Expr.eval, hx env steps i hs, hy env steps i hs]

/-- `BExpr.neq` is u64 *equality*, despite its name. -/
theorem EvalsW.iteEq {S : Array (Step K)} {x y t e : U64Expr K} {xw yw tw ew}
    (hx : EvalsW S x xw) (hy : EvalsW S y yw) (ht : EvalsW S t tw) (he : EvalsW S e ew) :
    EvalsW S (.ite (.neq x y) t e) (fun env => if xw env = yw env then tw env else ew env) :=
  fun env steps i hs => by
  simp only [U64Expr.eval, BExpr.eval, decide_eq_true_eq, hx env steps i hs, hy env steps i hs]
  split
  · exact ht env steps i hs
  · exact he env steps i hs

/-- A digit the `EvalsU` layer computes is the word of its value. -/
theorem EvalsW.ofEvalsU {S : Array (Step K)} {e : U64Expr K} {v} (h : EvalsU S e v) :
    EvalsW S e (fun env => UInt64.ofNat (v env)) := fun env steps i hs => by
  show _ = UInt64.ofNat (v env)
  rw [← h env steps i hs, UInt64.ofNat_toNat]

theorem EvalsW.toEvalsU {S : Array (Step K)} {e : U64Expr K} {w} (h : EvalsW S e w) :
    EvalsU S e (fun env => (w env).toNat) :=
  fun env steps i hs => congrArg UInt64.toNat (h env steps i hs)

theorem ComputesW.letU {S : Array (Step K)} {e : U64Expr K} {w}
    (h : EvalsW S e w) : ComputesW S (Witgen.letU e) w :=
  let ⟨hp, hu⟩ := ComputesU.letU h.toEvalsU
  ⟨hp, fun env steps i hs => UInt64.toNat_inj.mp (hu env steps i hs)⟩

/-! ## Limbs and accumulators -/

/-- `Limbs8` as expressions. -/
structure L8 (K : Type) where
  l0 : U64Expr K
  l1 : U64Expr K
  l2 : U64Expr K
  l3 : U64Expr K
  l4 : U64Expr K
  l5 : U64Expr K
  l6 : U64Expr K
  l7 : U64Expr K

/-- `State9` as expressions. -/
structure S9 (K : Type) where
  t0 : U64Expr K
  t1 : U64Expr K
  t2 : U64Expr K
  t3 : U64Expr K
  t4 : U64Expr K
  t5 : U64Expr K
  t6 : U64Expr K
  t7 : U64Expr K
  t8 : U64Expr K

def EvalsL8 (S : Array (Step K)) (a : L8 K) (A : ProverEnvironment K → Limbs8) : Prop :=
  EvalsW S a.l0 (fun env => (A env).l0) ∧ EvalsW S a.l1 (fun env => (A env).l1) ∧
  EvalsW S a.l2 (fun env => (A env).l2) ∧ EvalsW S a.l3 (fun env => (A env).l3) ∧
  EvalsW S a.l4 (fun env => (A env).l4) ∧ EvalsW S a.l5 (fun env => (A env).l5) ∧
  EvalsW S a.l6 (fun env => (A env).l6) ∧ EvalsW S a.l7 (fun env => (A env).l7)

def EvalsS9 (S : Array (Step K)) (t : S9 K) (T : ProverEnvironment K → State9) : Prop :=
  EvalsW S t.t0 (fun env => (T env).t0) ∧ EvalsW S t.t1 (fun env => (T env).t1) ∧
  EvalsW S t.t2 (fun env => (T env).t2) ∧ EvalsW S t.t3 (fun env => (T env).t3) ∧
  EvalsW S t.t4 (fun env => (T env).t4) ∧ EvalsW S t.t5 (fun env => (T env).t5) ∧
  EvalsW S t.t6 (fun env => (T env).t6) ∧ EvalsW S t.t7 (fun env => (T env).t7) ∧
  EvalsW S t.t8 (fun env => (T env).t8)

@[inherit_doc Computes]
abbrev ComputesL8 (S : Array (Step K)) (p : M K (L8 K))
    (A : ProverEnvironment K → Limbs8) : Prop := Computes EvalsL8 S p A

@[inherit_doc Computes]
abbrev ComputesS9 (S : Array (Step K)) (p : M K (S9 K))
    (T : ProverEnvironment K → State9) : Prop := Computes EvalsS9 S p T

theorem EvalsL8.mono {S S' : Array (Step K)} {a : L8 K} {A}
    (h : EvalsL8 S a A) (hS : S.toList <+: S'.toList) : EvalsL8 S' a A := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h0.mono hS, h1.mono hS, h2.mono hS, h3.mono hS, h4.mono hS, h5.mono hS, h6.mono hS,
    h7.mono hS⟩

theorem EvalsS9.mono {S S' : Array (Step K)} {t : S9 K} {T}
    (h : EvalsS9 S t T) (hS : S.toList <+: S'.toList) : EvalsS9 S' t T := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h0.mono hS, h1.mono hS, h2.mono hS, h3.mono hS, h4.mono hS, h5.mono hS, h6.mono hS,
    h7.mono hS, h8.mono hS⟩

open Lean Meta Elab Tactic in
/-- Lift every `EvalsW`, `EvalsL8` and `EvalsS9` hypothesis at the state the prefix `hS`
starts from to the state it ends at. Lifted facts move to the end of the context, so the
facts of one proof need distinct names. -/
local elab "lift_evals " hS:term : tactic => withMainContext do
  let hS ← elabTerm hS none
  let mut lifted : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for d in ← getLCtx do
    let some n := (← instantiateMVars d.type).getAppFn.constName? | continue
    if d.isImplementationDetail || !([``EvalsW, ``EvalsL8, ``EvalsS9].contains n) then continue
    if let some pf ← observing? (mkAppM (n ++ `mono) #[d.toExpr, hS]) then
      lifted := lifted.push { userName := d.userName, type := ← inferType pf, value := pf }
      old := old.push d.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses lifted
  replaceMainGoal [← g.tryClearMany old]

/-- `bindC x hx := h`: run the builder `h` is about, call its result `x` and the fact about
it `hx`, and lift every other fact to the new state. -/
local macro "bindC " x:ident hx:ident " := " h:term : tactic =>
  `(tactic| (refine Computes.bind $h fun _ $x hS $hx => ?_; lift_evals hS))

/-- `letW x hx := h`: the same for binding with `letU` the expression `h` is about. -/
local macro "letW " x:ident hx:ident " := " h:term : tactic =>
  `(tactic| bindC $x $hx := ComputesW.letU $h)

/-- A constant as limb expressions. -/
def L8.const (x : Limbs8) : L8 K :=
  ⟨.const x.l0, .const x.l1, .const x.l2, .const x.l3, .const x.l4, .const x.l5, .const x.l6,
    .const x.l7⟩

theorem evalsL8_const {S : Array (Step K)} (x : Limbs8) :
    EvalsL8 S (L8.const x : L8 K) (fun _ => x) :=
  ⟨.const _, .const _, .const _, .const _, .const _, .const _, .const _, .const _⟩

/-- The zero accumulator. -/
def S9.zero : S9 K :=
  ⟨.const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0⟩

def S9.toL8 (t : S9 K) : L8 K := ⟨t.t0, t.t1, t.t2, t.t3, t.t4, t.t5, t.t6, t.t7⟩

/-- Bind every limb, so that each is computed once however often it is read. -/
def bindL8 (a : L8 K) : M K (L8 K) := do
  return ⟨← letU a.l0, ← letU a.l1, ← letU a.l2, ← letU a.l3, ← letU a.l4, ← letU a.l5,
    ← letU a.l6, ← letU a.l7⟩

theorem computesL8_bindL8 {S : Array (Step K)} {a : L8 K} {A} (h : EvalsL8 S a A) :
    ComputesL8 S (bindL8 a) A := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  letW x0 g0 := h0
  letW x1 g1 := h1
  letW x2 g2 := h2
  letW x3 g3 := h3
  letW x4 g4 := h4
  letW x5 g5 := h5
  letW x6 g6 := h6
  letW x7 g7 := h7
  exact Computes.pure ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩

/-! ## CIOS, after `MontDefs` -/

/-- `t + x * y + c`, the sum `macLo` and `macHi` take apart. -/
def macE (t x y c : U64Expr K) : U64Expr K := .add (.add t (.mul x y)) c

/-- Its low limb, as `macLo`, `adcLo` and `sbbLo` take it. -/
def loE (s : U64Expr K) : U64Expr K := .land s (.const mask)

/-- Its carry, as `macHi` and `adcCo` take it. -/
def hiE (s : U64Expr K) : U64Expr K := .shiftR s (.const 32)

/-- `mulAccum`: each sum is bound, as both its low limb and its carry are read. -/
def mulAccumP (a : L8 K) (bi : U64Expr K) (t : S9 K) : M K (S9 K) := do
  let s0 ← letU (macE t.t0 a.l0 bi (.const 0))
  let s1 ← letU (macE t.t1 a.l1 bi (hiE s0))
  let s2 ← letU (macE t.t2 a.l2 bi (hiE s1))
  let s3 ← letU (macE t.t3 a.l3 bi (hiE s2))
  let s4 ← letU (macE t.t4 a.l4 bi (hiE s3))
  let s5 ← letU (macE t.t5 a.l5 bi (hiE s4))
  let s6 ← letU (macE t.t6 a.l6 bi (hiE s5))
  let s7 ← letU (macE t.t7 a.l7 bi (hiE s6))
  return ⟨loE s0, loE s1, loE s2, loE s3, loE s4, loE s5, loE s6, loE s7, .add t.t8 (hiE s7)⟩

/-- `mulReduce`. Limb 0's sum is only read for its carry, so it is not bound. -/
def mulReduceP (q : Limbs8) (negInv : UInt64) (s : S9 K) : M K (S9 K) := do
  let m ← letU (.land (.mul (.land s.t0 (.const mask)) (.const negInv)) (.const mask))
  let v1 ← letU (macE s.t1 m (.const q.l1) (hiE (macE s.t0 m (.const q.l0) (.const 0))))
  let v2 ← letU (macE s.t2 m (.const q.l2) (hiE v1))
  let v3 ← letU (macE s.t3 m (.const q.l3) (hiE v2))
  let v4 ← letU (macE s.t4 m (.const q.l4) (hiE v3))
  let v5 ← letU (macE s.t5 m (.const q.l5) (hiE v4))
  let v6 ← letU (macE s.t6 m (.const q.l6) (hiE v5))
  let v7 ← letU (macE s.t7 m (.const q.l7) (hiE v6))
  let w ← letU (.add (.add s.t8 (hiE v7)) (.const 0))
  return ⟨loE v1, loE v2, loE v3, loE v4, loE v5, loE v6, loE v7, loE w, hiE w⟩

def mulRoundP (q : Limbs8) (negInv : UInt64) (a : L8 K) (bi : U64Expr K) (t : S9 K) :
    M K (S9 K) := do
  mulReduceP q negInv (← mulAccumP a bi t)

/-- `x - y - b` for a constant `y`. The IR has no subtraction; `-y` and `-1` are words. -/
def sbbE (x : U64Expr K) (y : UInt64) (b : U64Expr K) : U64Expr K :=
  .add (.add x (.const (-y))) (.mul (.const (-1)) b)

/-- The borrow `sbbBo` reads off the sign bit. -/
def boE (d : U64Expr K) : U64Expr K := .shiftR d (.const 63)

/-- `condSub`: subtract `q` unless that borrows. Each result limb is bound, as a product
reads every limb of its operands eight times. -/
def condSubP (q : Limbs8) (t : L8 K) : M K (L8 K) := do
  let d0 ← letU (sbbE t.l0 q.l0 (.const 0))
  let d1 ← letU (sbbE t.l1 q.l1 (boE d0))
  let d2 ← letU (sbbE t.l2 q.l2 (boE d1))
  let d3 ← letU (sbbE t.l3 q.l3 (boE d2))
  let d4 ← letU (sbbE t.l4 q.l4 (boE d3))
  let d5 ← letU (sbbE t.l5 q.l5 (boE d4))
  let d6 ← letU (sbbE t.l6 q.l6 (boE d5))
  let d7 ← letU (sbbE t.l7 q.l7 (boE d6))
  let keep : BExpr K := .neq (boE d7) (.const 0)
  return ⟨← letU (.ite keep (loE d0) t.l0), ← letU (.ite keep (loE d1) t.l1),
    ← letU (.ite keep (loE d2) t.l2), ← letU (.ite keep (loE d3) t.l3),
    ← letU (.ite keep (loE d4) t.l4), ← letU (.ite keep (loE d5) t.l5),
    ← letU (.ite keep (loE d6) t.l6), ← letU (.ite keep (loE d7) t.l7)⟩

/-- `mul`: eight rounds and a conditional subtraction, 152 steps. -/
def montMulP (q : Limbs8) (negInv : UInt64) (a b : L8 K) : M K (L8 K) := do
  let t ← mulRoundP q negInv a b.l0 S9.zero
  let t ← mulRoundP q negInv a b.l1 t
  let t ← mulRoundP q negInv a b.l2 t
  let t ← mulRoundP q negInv a b.l3 t
  let t ← mulRoundP q negInv a b.l4 t
  let t ← mulRoundP q negInv a b.l5 t
  let t ← mulRoundP q negInv a b.l6 t
  let t ← mulRoundP q negInv a b.l7 t
  condSubP q t.toL8

/-- `powBits`. -/
def powBitsP (q : Limbs8) (negInv : UInt64) (x : L8 K) (bits : List Bool) (acc : L8 K) :
    M K (L8 K) :=
  bits.foldlM (fun acc b => do
    let sq ← montMulP q negInv acc acc
    if b then montMulP q negInv sq x else pure sq) acc

/-- `quotientLimbs`. -/
def quotientP (n d : L8 K) : M K (L8 K) := do
  let dM ← montMulP qLimbs qNegInv (L8.const r2Limbs) d
  let inv ← powBitsP qLimbs qNegInv dM fermatBits dM
  montMulP qLimbs qNegInv inv n

/-! Each expression lemma states its word in the shape the `MontDefs` function writes it, so
the simulations below close by unfolding that function. -/

theorem EvalsW.mac {S : Array (Step K)} {t x y c : U64Expr K} {tw xw yw cw}
    (ht : EvalsW S t tw) (hx : EvalsW S x xw) (hy : EvalsW S y yw) (hc : EvalsW S c cw) :
    EvalsW S (macE t x y c) (fun env => tw env + xw env * yw env + cw env) :=
  (ht.add (hx.mul hy)).add hc

theorem EvalsW.lo {S : Array (Step K)} {s : U64Expr K} {sw} (h : EvalsW S s sw) :
    EvalsW S (loE s) (fun env => sw env &&& mask) :=
  h.land (.const mask)

theorem EvalsW.hi {S : Array (Step K)} {s : U64Expr K} {sw} (h : EvalsW S s sw) :
    EvalsW S (hiE s) (fun env => sw env >>> 32) :=
  h.shiftR (.const 32)

theorem EvalsW.sbb {S : Array (Step K)} {x b : U64Expr K} {xw bw} (hx : EvalsW S x xw)
    (y : UInt64) (hb : EvalsW S b bw) :
    EvalsW S (sbbE x y b) (fun env => xw env - y - bw env) :=
  ((hx.add (.const (-y))).add ((EvalsW.const (-1)).mul hb)).congr fun env => by grind

theorem EvalsW.bo {S : Array (Step K)} {d : U64Expr K} {dw} (h : EvalsW S d dw) :
    EvalsW S (boE d) (fun env => dw env >>> 63) :=
  h.shiftR (.const 63)

theorem evalsS9_zero {S : Array (Step K)} : EvalsS9 S (S9.zero : S9 K) (fun _ => State9.zero) :=
  ⟨.const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0⟩

theorem EvalsS9.toL8 {S : Array (Step K)} {t : S9 K} {T} (h : EvalsS9 S t T) :
    EvalsL8 S t.toL8 (fun env => (T env).toLimbs8) :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- `condSub` read limb by limb, its branch condition an equation. -/
theorem condSub_limb (q t : Limbs8) (f : Limbs8 → UInt64) :
    f (condSub q t) = if subBorrow t q = 0 then f (subLimbs t q) else f t := by
  rw [condSub, apply_ite f]
  simp only [beq_iff_eq]

theorem computesS9_mulAccumP {S : Array (Step K)} {a : L8 K} {bi : U64Expr K} {t : S9 K}
    {A B T} (ha : EvalsL8 S a A) (hb : EvalsW S bi B) (ht : EvalsS9 S t T) :
    ComputesS9 S (mulAccumP a bi t) (fun env => mulAccum (A env) (B env) (T env)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := ht
  letW s0 h0 := t0.mac a0 hb (.const 0)
  letW s1 h1 := t1.mac a1 hb h0.hi
  letW s2 h2 := t2.mac a2 hb h1.hi
  letW s3 h3 := t3.mac a3 hb h2.hi
  letW s4 h4 := t4.mac a4 hb h3.hi
  letW s5 h5 := t5.mac a5 hb h4.hi
  letW s6 h6 := t6.mac a6 hb h5.hi
  letW s7 h7 := t7.mac a7 hb h6.hi
  exact Computes.pure ⟨h0.lo, h1.lo, h2.lo, h3.lo, h4.lo, h5.lo, h6.lo, h7.lo, t8.add h7.hi⟩

theorem computesS9_mulReduceP (q : Limbs8) (negInv : UInt64) {S : Array (Step K)} {s : S9 K}
    {T} (hs : EvalsS9 S s T) :
    ComputesS9 S (mulReduceP q negInv s) (fun env => mulReduce q negInv (T env)) := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hs
  letW m hm := ((t0.land (.const mask)).mul (.const negInv)).land (.const mask)
  letW v1 h1 := t1.mac hm (.const q.l1) (t0.mac hm (.const q.l0) (.const 0)).hi
  letW v2 h2 := t2.mac hm (.const q.l2) h1.hi
  letW v3 h3 := t3.mac hm (.const q.l3) h2.hi
  letW v4 h4 := t4.mac hm (.const q.l4) h3.hi
  letW v5 h5 := t5.mac hm (.const q.l5) h4.hi
  letW v6 h6 := t6.mac hm (.const q.l6) h5.hi
  letW v7 h7 := t7.mac hm (.const q.l7) h6.hi
  letW w hw := (t8.add h7.hi).add (.const 0)
  exact Computes.pure ⟨h1.lo, h2.lo, h3.lo, h4.lo, h5.lo, h6.lo, h7.lo, hw.lo, hw.hi⟩

theorem computesS9_mulRoundP (q : Limbs8) (negInv : UInt64) {S : Array (Step K)} {a : L8 K}
    {bi : U64Expr K} {t : S9 K} {A B T}
    (ha : EvalsL8 S a A) (hb : EvalsW S bi B) (ht : EvalsS9 S t T) :
    ComputesS9 S (mulRoundP q negInv a bi t)
      (fun env => mulRound q negInv (A env) (B env) (T env)) :=
  Computes.bind (computesS9_mulAccumP ha hb ht) fun _ _ _ hs => computesS9_mulReduceP q negInv hs

theorem computesL8_condSubP (q : Limbs8) {S : Array (Step K)} {t : L8 K} {T}
    (ht : EvalsL8 S t T) :
    ComputesL8 S (condSubP q t) (fun env => condSub q (T env)) := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := ht
  letW d0 h0 := t0.sbb q.l0 (.const 0)
  letW d1 h1 := t1.sbb q.l1 h0.bo
  letW d2 h2 := t2.sbb q.l2 h1.bo
  letW d3 h3 := t3.sbb q.l3 h2.bo
  letW d4 h4 := t4.sbb q.l4 h3.bo
  letW d5 h5 := t5.sbb q.l5 h4.bo
  letW d6 h6 := t6.sbb q.l6 h5.bo
  letW d7 h7 := t7.sbb q.l7 h6.bo
  -- `h7.bo` is the word of `subBorrow`, and `hk.lo` that of limb `k` of `subLimbs`
  letW o0 g0 := (h7.bo.iteEq (.const 0) h0.lo t0).congr fun env =>
    (condSub_limb q (T env) Limbs8.l0).symm
  letW o1 g1 := (h7.bo.iteEq (.const 0) h1.lo t1).congr fun env =>
    (condSub_limb q (T env) Limbs8.l1).symm
  letW o2 g2 := (h7.bo.iteEq (.const 0) h2.lo t2).congr fun env =>
    (condSub_limb q (T env) Limbs8.l2).symm
  letW o3 g3 := (h7.bo.iteEq (.const 0) h3.lo t3).congr fun env =>
    (condSub_limb q (T env) Limbs8.l3).symm
  letW o4 g4 := (h7.bo.iteEq (.const 0) h4.lo t4).congr fun env =>
    (condSub_limb q (T env) Limbs8.l4).symm
  letW o5 g5 := (h7.bo.iteEq (.const 0) h5.lo t5).congr fun env =>
    (condSub_limb q (T env) Limbs8.l5).symm
  letW o6 g6 := (h7.bo.iteEq (.const 0) h6.lo t6).congr fun env =>
    (condSub_limb q (T env) Limbs8.l6).symm
  letW o7 g7 := (h7.bo.iteEq (.const 0) h7.lo t7).congr fun env =>
    (condSub_limb q (T env) Limbs8.l7).symm
  exact Computes.pure ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩

theorem computesL8_montMulP (q : Limbs8) (negInv : UInt64) {S : Array (Step K)} {a b : L8 K} {A B}
    (ha : EvalsL8 S a A) (hb : EvalsL8 S b B) :
    ComputesL8 S (montMulP q negInv a b) (fun env => mul q negInv (A env) (B env)) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hb
  bindC t1 h1 := computesS9_mulRoundP q negInv ha b0 evalsS9_zero
  bindC t2 h2 := computesS9_mulRoundP q negInv ha b1 h1
  bindC t3 h3 := computesS9_mulRoundP q negInv ha b2 h2
  bindC t4 h4 := computesS9_mulRoundP q negInv ha b3 h3
  bindC t5 h5 := computesS9_mulRoundP q negInv ha b4 h4
  bindC t6 h6 := computesS9_mulRoundP q negInv ha b5 h5
  bindC t7 h7 := computesS9_mulRoundP q negInv ha b6 h6
  bindC t8 h8 := computesS9_mulRoundP q negInv ha b7 h7
  exact computesL8_condSubP q h8.toL8

theorem computesL8_powBitsP (q : Limbs8) (negInv : UInt64) {S : Array (Step K)} {x acc : L8 K}
    {X Acc} (hx : EvalsL8 S x X) (hacc : EvalsL8 S acc Acc) (bits : List Bool) :
    ComputesL8 S (powBitsP q negInv x bits acc)
      (fun env => powBits q negInv (X env) bits (Acc env)) := by
  induction bits generalizing S acc Acc with
  | nil => exact Computes.pure hacc
  | cons b bs ih =>
    refine Computes.bind (pv := fun env =>
        let sq := mul q negInv (Acc env) (Acc env)
        if b then mul q negInv sq (X env) else sq) ?_
      fun _ acc' hS hacc' => ih (hx.mono hS) hacc'
    bindC sq hsq := computesL8_montMulP q negInv hacc hacc
    cases b
    · exact Computes.pure hsq
    · exact computesL8_montMulP q negInv hsq hx

theorem computesL8_quotientP {S : Array (Step K)} {n d : L8 K} {N D}
    (hn : EvalsL8 S n N) (hd : EvalsL8 S d D) :
    ComputesL8 S (quotientP n d) (fun env => quotientLimbs (N env) (D env)) := by
  bindC dM hdM := computesL8_montMulP qLimbs qNegInv (evalsL8_const r2Limbs) hd
  bindC inv hinv := computesL8_powBitsP qLimbs qNegInv hdM hdM fermatBits
  exact computesL8_montMulP qLimbs qNegInv hinv hn

/-! ## Between digit lists and limbs -/

/-- The first eight digit expressions as limbs. -/
def L8.ofList (ds : List (U64Expr K)) : L8 K :=
  ⟨ds.getD 0 (.const 0), ds.getD 1 (.const 0), ds.getD 2 (.const 0), ds.getD 3 (.const 0),
    ds.getD 4 (.const 0), ds.getD 5 (.const 0), ds.getD 6 (.const 0), ds.getD 7 (.const 0)⟩

def L8.toList (a : L8 K) : List (U64Expr K) := [a.l0, a.l1, a.l2, a.l3, a.l4, a.l5, a.l6, a.l7]

/-- The limbs of a list of eight digits. -/
def limbsOfDigits (ds : List ℕ) : Limbs8 :=
  ⟨UInt64.ofNat (ds.getD 0 0), UInt64.ofNat (ds.getD 1 0), UInt64.ofNat (ds.getD 2 0),
    UInt64.ofNat (ds.getD 3 0), UInt64.ofNat (ds.getD 4 0), UInt64.ofNat (ds.getD 5 0),
    UInt64.ofNat (ds.getD 6 0), UInt64.ofNat (ds.getD 7 0)⟩

def digitsOfLimbs (x : Limbs8) : List ℕ :=
  [x.l0.toNat, x.l1.toNat, x.l2.toNat, x.l3.toNat, x.l4.toNat, x.l5.toNat, x.l6.toNat,
    x.l7.toNat]

theorem evalsL8_ofList {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (hlen : ds.length = 8) :
    EvalsL8 S (L8.ofList ds) (fun env => limbsOfDigits (dv env)) := by
  have hk : ∀ k, k < 8 →
      EvalsW S (ds.getD k (.const 0)) (fun env => UInt64.ofNat ((dv env).getD k 0)) := by
    intro k hk
    rw [getD_of_lt _ (by omega)]
    exact EvalsW.ofEvalsU (h.evals k (by omega))
  exact ⟨hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num), hk 3 (by norm_num),
    hk 4 (by norm_num), hk 5 (by norm_num), hk 6 (by norm_num), hk 7 (by norm_num)⟩

theorem limbsOfDigits_spec {ds : List ℕ} (hb : Bounded ds) (hlen : ds.length = 8) :
    (limbsOfDigits ds).Bounded ∧ (limbsOfDigits ds).toNat = lval ds := by
  match ds, hb, hlen with
  | [d0, d1, d2, d3, d4, d5, d6, d7], hb, _ =>
    have h : ∀ d ∈ [d0, d1, d2, d3, d4, d5, d6, d7], (UInt64.ofNat d).toNat = d ∧ d < 2 ^ 32 :=
      fun d hd =>
        have h32 : d < 2 ^ 32 := hb d hd
        ⟨by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h32.trans (by norm_num))], h32⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨⟨e0, b0⟩, ⟨e1, b1⟩, ⟨e2, b2⟩, ⟨e3, b3⟩, ⟨e4, b4⟩, ⟨e5, b5⟩, ⟨e6, b6⟩, ⟨e7, b7⟩⟩ := h
    simp only [limbsOfDigits, Limbs8.Bounded, Limbs8.toNat, List.getD_cons_zero,
      List.getD_cons_succ, e0, e1, e2, e3, e4, e5, e6, e7, lval_cons, lval_nil, base, W]
    exact ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, by ring⟩

theorem evalsBig_toList {S : Array (Step K)} {a : L8 K} {A} (h : EvalsL8 S a A)
    (hb : ∀ env, (A env).Bounded) :
    EvalsBig S a.toList (fun env => digitsOfLimbs (A env)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact .cons h0.toEvalsU (fun env => (hb env).1) <|
    .cons h1.toEvalsU (fun env => (hb env).2.1) <|
    .cons h2.toEvalsU (fun env => (hb env).2.2.1) <|
    .cons h3.toEvalsU (fun env => (hb env).2.2.2.1) <|
    .cons h4.toEvalsU (fun env => (hb env).2.2.2.2.1) <|
    .cons h5.toEvalsU (fun env => (hb env).2.2.2.2.2.1) <|
    .cons h6.toEvalsU (fun env => (hb env).2.2.2.2.2.2.1) <|
    .cons h7.toEvalsU (fun env => (hb env).2.2.2.2.2.2.2) .nil

theorem lval_digitsOfLimbs (x : Limbs8) : lval (digitsOfLimbs x) = x.toNat := by
  simp only [digitsOfLimbs, lval_cons, lval_nil, Limbs8.toNat, base, W]
  ring

end MontIR
end Solution.BabyJubJubScalarMulFixedBaseBLS12381
