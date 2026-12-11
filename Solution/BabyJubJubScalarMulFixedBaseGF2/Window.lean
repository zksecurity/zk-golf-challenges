import Solution.BabyJubJubScalarMulFixedBaseGF2.Arithmetic

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Binary

variable {m : Type → Type} {W : Type} [Monad m] (g : Gates m W)

/-- Each node splits its enable bit between its children using one AND.
Exactly one leaf contributes its public residue to the affine output. -/
def windowTree (table : Nat → Nat) (a : Word W) (offset : Nat) :
    (depth base : Nat) → W → m (Word W)
  | 0, base, enabled =>
    let residue := table base
    pure (.ofFn fun i => if residue.testBit i then enabled else g.const false)
  | depth+1, base, enabled => do
    let hi ← g.andGate enabled (wireAt g a (offset + depth))
    let lo ← g.xor enabled hi
    let left ← windowTree table a offset depth base lo
    let right ← windowTree table a offset depth (base + 2^depth) hi
    Vector.ofFnM fun i => g.xor left[i] right[i]

def windowTerm (k : Nat) (a : Word W) (i : Nat) : m (Word W) :=
  windowTree g (fun d => (k * (d * 2^(8*i))) % modulus)
    a (8*i) 8 0 (g.const true)

def windowSum (k : Nat) (a : Word W) : Nat → m (Word W)
  | 0 => windowTerm g k a 0
  | i+1 => do
    let acc ← windowSum k a i
    let residue ← windowTerm g k a (i+1)
    modAdd g acc residue

/-- Thirty-two little-endian windows cover the 254-bit input. -/
def windowMulConst (k : Nat) (a : Word W) : m (Word W) := windowSum g k a 31

private theorem wordXor (a b : Word Bool) (i : Fin 254) :
    ((Vector.ofFnM (m := Id) (fun j : Fin 254 => a[j] ^^ b[j])).run)[i.val] = (a[i.val] ^^ b[i.val]) := by
  rw [show (Vector.ofFnM (m := Id) fun j : Fin 254 => a[j] ^^ b[j]).run =
    Vector.ofFn (fun j : Fin 254 => a[j] ^^ b[j]) from Vector.ofFnM_pure (m := Id) (f := _)]
  exact Vector.getElem_ofFn _

private theorem windowTree_bit (table : Nat → Nat) (a : Word Bool) (off depth base : Nat)
    (enabled : Bool) (i : Fin 254) :
    ((windowTree boolGates table a off depth base enabled).run)[i.val] =
      (enabled && (table (base + prefixValue (fun j => wireAt boolGates a (off+j)) depth)).testBit i) := by
  induction depth generalizing base enabled with
  | zero =>
    change (Vector.ofFn (fun i : Fin 254 => if (table base).testBit i then enabled else false))[i.val] = _
    rw [Vector.getElem_ofFn]
    simp [prefixValue]
    cases (table base).testBit i <;> simp
  | succ d ih =>
    let b := wireAt boolGates a (off+d)
    let l := (windowTree boolGates table a off d base (enabled ^^ (enabled && b))).run
    let r := (windowTree boolGates table a off d (base + 2^d) (enabled && b)).run
    change ((Vector.ofFnM (m := Id) (fun j : Fin 254 => l[j] ^^ r[j])).run)[i.val] = _
    rw [wordXor, show l[i.val] = _ from ih base (enabled ^^ (enabled && b)),
      show r[i.val] = _ from ih (base+2^d) (enabled && b), prefixValue_succ]
    change _ = (enabled && (table (base + (prefixValue _ d + 2^d * b.toNat))).testBit i)
    cases enabled <;> cases b <;> simp [Nat.add_assoc, Nat.add_comm]

private theorem prefixValue_split (bits : Nat → Bool) (offset n : Nat) :
    prefixValue bits (offset+n) =
      prefixValue bits offset + 2^offset * prefixValue (fun j => bits (offset+j)) n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih => rw [Nat.add_succ, prefixValue_succ, ih, prefixValue_succ (fun j => _), pow_add]; ring

private abbrev q := modulus

private theorem windowTerm_value (k : Nat) (a : Word Bool) (i : Nat) :
    value ((windowTerm boolGates k a i).run) =
      (k * (prefixValue (fun j => wireAt boolGates a (8*i+j)) 8 * 2^(8*i))) % q := by
  let d := prefixValue (fun j => wireAt boolGates a (8*i+j)) 8
  let n := (k * (d * 2^(8*i))) % q
  have heq : (windowTerm boolGates k a i).run = literal boolGates n := by
    ext j hj
    have h := windowTree_bit (fun d => (k * (d * 2^(8*i))) % q) a (8*i) 8 0 true ⟨j,hj⟩
    simpa only [windowTerm, boolGates, id_eq, n, d, Nat.zero_add, Bool.true_and, literal, Vector.getElem_ofFn] using h
  rw [heq, value_literal]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : q > 0)) (by decide : q < 2^254))

private theorem windowSum_value (k : Nat) (a : Word Bool) (i : Nat) :
    value ((windowSum boolGates k a i).run) =
      (k * prefixValue (wireAt boolGates a) (8*(i+1))) % q := by
  induction i with
  | zero => simpa only [windowSum, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one] using windowTerm_value k a 0
  | succ i ih =>
    change value ((modAdd boolGates ((windowSum boolGates k a i).run)
      ((windowTerm boolGates k a (i+1)).run)).run) = _
    have hp : 0 < q := by decide
    have ha : value ((windowSum boolGates k a i).run) < q := ih ▸ Nat.mod_lt _ hp
    have hb : value ((windowTerm boolGates k a (i+1)).run) < q := windowTerm_value _ _ _ ▸ Nat.mod_lt _ hp
    rw [modAdd_correct _ _ ha hb, ih, windowTerm_value, Nat.add_mod_mod, Nat.mod_add_mod,
      show 8*(i+1+1) = 8*(i+1)+8 by omega, prefixValue_split _ (8*(i+1)) 8]
    apply congrArg (· % q)
    ring

theorem windowMulConst_correct (k : Nat) (a : Word Bool) :
    value ((windowMulConst boolGates k a).run) = (k * value a) % q := by
  unfold windowMulConst
  rw [windowSum_value]
  apply congrArg (fun n => (k*n) % q)
  change prefixValue (wireAt boolGates a) (254+2) = prefixValue (wireAt boolGates a) 254
  rw [prefixValue_split]
  have hz : prefixValue (fun j => wireAt boolGates a (254+j)) 2 = 0 := by
    simp [prefixValue, wireAt]
  simp [hz]

end Solution.BabyJubJubScalarMulFixedBaseGF2.Binary
