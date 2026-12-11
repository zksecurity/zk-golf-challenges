import Solution.BabyJubJubScalarMulFixedBaseGF2.Window

/-! Schoolbook multiplication with a sliding 254-bit window, then a single fold of the
high word by `2^254 mod q`. Built from the public `mask`, `addWide`, `reduce`, `modAdd`
and `windowMulConst`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Binary

variable {m : Type → Type} {W : Type} [Monad m] (g : Gates m W)

/-- Run `step 0, …, step (n-1)` in order on an arbitrary state. -/
def iterateM {σ : Type} (step : Nat → σ → m σ) (start : σ) : Nat → m σ
  | 0 => pure start
  | n+1 => do step n (← iterateM step start n)

/-- Drop bit 0 of a sum and put its carry on top, moving the window up one place. -/
def shiftIn (s : Word W) (c : W) : Word W :=
  Vector.ofFn fun i => if h : i.val + 1 < 254 then s[i.val + 1] else c

/-- The window holds bits [i, i+254) of the partial product. Adding `b_i·a` makes
bit i final, so it moves to the low word. -/
def schoolStep (a b : Word W) (i : Nat) (st : Word W × Word W) : m (Word W × Word W) := do
  let term ← mask g (wireAt g b i) a
  let (sum, carry) ← addWide g st.2 term
  return (st.1.setIfInBounds i sum[0], shiftIn sum carry)

/-- The 508-bit product as (low, high). The window starts at zero, so bit 0 needs
the mask alone and only 253 additions remain. -/
def schoolProduct (a b : Word W) : m (Word W × Word W) := do
  let first ← mask g (wireAt g b 0) a
  iterateM (fun i => schoolStep g a b (i+1)) (first, shiftIn first (g.const false)) 253

/-- `a·b mod q` for any two 254-bit words. `windowMulConst` folds the high word without
a bound on it, and the low word is below `2^254 < 2q`, so one `reduce` suffices. -/
def mulSchool (a b : Word W) : m (Word W) := do
  let (low, high) ← schoolProduct g a b
  let folded ← windowMulConst g (2^254 % modulus) high
  let reduced ← reduce g low (g.const false)
  modAdd g reduced folded

private abbrev q : Nat := modulus

/-- Invariant reasoning for `iterateM` without unrolling it. -/
theorem iterateM_induction {σ : Type} (step : Nat → σ → Id σ) (start : σ) (P : Nat → σ → Prop)
    (N : Nat) (h0 : P 0 start) (hs : ∀ n st, n < N → P n st → P (n+1) (step n st).run) :
    ∀ n ≤ N, P n (iterateM step start n).run := by
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n _ (by omega) (ih (by omega))

private theorem masked_value (bit : Bool) (a : Word Bool) :
    value ((mask boolGates bit a).run) = value a * bit.toNat := by
  rw [mask_bool]
  cases bit <;> simp [value_literal]

private theorem prefixValue_split (bits : Nat → Bool) (offset n : Nat) :
    prefixValue bits (offset+n) =
      prefixValue bits offset + 2^offset * prefixValue (fun j => bits (offset+j)) n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih => rw [Nat.add_succ, prefixValue_succ, ih, prefixValue_succ (fun j => _), pow_add]; ring

theorem shiftIn_value (s : Word Bool) (c : Bool) :
    2 * value (shiftIn s c) + s[0].toNat = value s + 2^254 * c.toNat := by
  have hlow : prefixValue (wireAt boolGates (shiftIn s c)) 253 =
      prefixValue (fun j => wireAt boolGates s (1 + j)) 253 := by
    unfold prefixValue
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 < 254 := by have := Finset.mem_range.mp hj; omega
    dsimp only
    rw [wireAt_bool_get (shiftIn s c) j (by omega), wireAt_bool_get s (1 + j) (by omega)]
    simp [shiftIn, hj', Nat.add_comm]
  have htop : wireAt boolGates (shiftIn s c) 253 = c := by
    rw [wireAt_bool_get _ _ (by decide)]
    simp [shiftIn]
  have hv : value (shiftIn s c) = prefixValue (wireAt boolGates (shiftIn s c)) 253 +
      2^253 * (wireAt boolGates (shiftIn s c) 253).toNat := prefixValue_succ _ 253
  have hs : value s = prefixValue (wireAt boolGates s) 1 +
      2^1 * prefixValue (fun j => wireAt boolGates s (1 + j)) 253 := prefixValue_split _ 1 253
  have h1 : prefixValue (wireAt boolGates s) 1 = s[0].toNat := by
    rw [prefixValue_succ, wireAt_bool_get _ _ (by decide)]
    simp [prefixValue]
  rw [hv, hs, hlow, htop, h1]
  ring

/-- Kept apart from `schoolStep_value` so that `x` is a variable: the kernel replays `simp`'s
definitional `Option.getD (some x) = x` step, and for an `addWide` output bit it evaluates all
254 ripple stages to do so, which needs about 1.9 MB of stack. -/
private theorem wireAt_setIfInBounds_self (w : Word Bool) (i : Nat) (hi : i < 254) (x : Bool) :
    wireAt boolGates (w.setIfInBounds i x) i = x := by
  simp [wireAt, Vector.toArray_setIfInBounds, hi]

attribute [local irreducible] addWide mask

/-- Step i keeps `(low bits below i) + 2^i·window = a·(b mod 2^i)`. -/
theorem schoolStep_value (a b : Word Bool) (i : Nat) (hi : i < 254) (st : Word Bool × Word Bool)
    (h : prefixValue (wireAt boolGates st.1) i + 2^i * value st.2 =
      value a * prefixValue (wireAt boolGates b) i) :
    prefixValue (wireAt boolGates (schoolStep boolGates a b i st).run.1) (i+1) +
      2^(i+1) * value (schoolStep boolGates a b i st).run.2 =
      value a * prefixValue (wireAt boolGates b) (i+1) := by
  let term := (mask boolGates (wireAt boolGates b i) a).run
  let r := (addWide boolGates st.2 term).run
  have hr : value r.1 + 2^254 * r.2.toNat = value st.2 + value term := addWide_correct _ _
  have ht : value term = value a * (wireAt boolGates b i).toNat := masked_value _ _
  have hsh := shiftIn_value r.1 r.2
  change prefixValue (wireAt boolGates (st.1.setIfInBounds i r.1[0])) (i+1) +
    2^(i+1) * value (shiftIn r.1 r.2) = _
  have hbit : wireAt boolGates (st.1.setIfInBounds i r.1[0]) i = r.1[0] :=
    wireAt_setIfInBounds_self _ _ hi _
  rw [prefixValue_succ, prefixValue_set, hbit, prefixValue_succ (wireAt boolGates b), pow_succ]
  calc prefixValue (wireAt boolGates st.1) i + 2^i * r.1[0].toNat +
        2^i * 2 * value (shiftIn r.1 r.2)
      = prefixValue (wireAt boolGates st.1) i +
          2^i * (2 * value (shiftIn r.1 r.2) + r.1[0].toNat) := by ring
    _ = prefixValue (wireAt boolGates st.1) i + 2^i * value st.2 + 2^i * value term := by
          rw [hsh, hr]; ring
    _ = _ := by rw [h, ht]; ring

attribute [local irreducible] schoolStep iterateM

/-- The low and high words hold the exact 508-bit product. -/
theorem schoolProduct_correct (a b : Word Bool) :
    let (low, high) := (schoolProduct boolGates a b).run
    value low + 2^254 * value high = value a * value b := by
  let first := (mask boolGates (wireAt boolGates b 0) a).run
  let P := fun n (st : Word Bool × Word Bool) =>
    prefixValue (wireAt boolGates st.1) (n+1) + 2^(n+1) * value st.2 =
      value a * prefixValue (wireAt boolGates b) (n+1)
  have h0 : P 0 (first, shiftIn first false) := by
    have hf : value first = value a * (wireAt boolGates b 0).toNat := masked_value _ _
    have hsh := shiftIn_value first false
    have h1 : prefixValue (wireAt boolGates first) 1 = first[0].toNat := by
      rw [prefixValue_succ, wireAt_bool_get _ _ (by decide)]
      simp [prefixValue]
    change prefixValue (wireAt boolGates first) 1 + 2^1 * value (shiftIn first false) =
      value a * prefixValue (wireAt boolGates b) 1
    rw [h1, prefixValue_succ (wireAt boolGates b)]
    simp only [Bool.toNat_false, mul_zero, add_zero] at hsh
    simp only [prefixValue, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
    omega
  have hn := iterateM_induction (fun i => schoolStep boolGates a b (i+1))
    (first, shiftIn first false) P 253 h0
    (fun n st hlt hst => schoolStep_value a b (n+1) (by omega) st hst) 253 le_rfl
  exact hn

attribute [local irreducible] schoolProduct windowMulConst reduce modAdd

/-- Neither operand needs to be canonical. -/
theorem mulSchool_correct (a b : Word Bool) :
    value ((mulSchool boolGates a b).run) = value a * value b % q := by
  let p := (schoolProduct boolGates a b).run
  have hp : value p.1 + 2^254 * value p.2 = value a * value b := schoolProduct_correct a b
  have hlow : value p.1 + 2^254 * false.toNat < 2 * q := by
    have h := prefixValue_lt (wireAt boolGates p.1) 254
    change value p.1 < 2^254 at h
    have hR : (2:Nat)^254 < 2 * q := by decide
    simp only [Bool.toNat_false, mul_zero, add_zero]
    omega
  have hr := reduce_correct p.1 false hlow
  have hf := windowMulConst_correct (2^254 % q) p.2
  have hq : 0 < q := by decide
  have hr' : value (reduce boolGates p.1 false).run < q := by rw [hr]; exact Nat.mod_lt _ hq
  have hf' : value (windowMulConst boolGates (2^254 % q) p.2).run < q := by
    rw [hf]; exact Nat.mod_lt _ hq
  change value ((modAdd boolGates (reduce boolGates p.1 false).run
    (windowMulConst boolGates (2^254 % q) p.2).run).run) = _
  rw [modAdd_correct _ _ hr' hf', hr, hf,
    Nat.mod_mul_mod, ← Nat.add_mod, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, hp]

end Solution.BabyJubJubScalarMulFixedBaseGF2.Binary
