import Challenge.Specs.PoseidonBN254

namespace Solution.PoseidonBN254GF2.Binary

structure Gates (m : Type → Type) (W : Type) where
  const : Bool → W
  xor : W → W → m W
  andGate : W → W → m W

abbrev Word (W : Type) := Vector W 254

variable {m : Type → Type} {W : Type} [Monad m] (g : Gates m W)

/-- Bits are in the same little-endian order as the challenge input. -/
def literal (k : Nat) : Word W := Vector.ofFn fun i => g.const (k.testBit i)

def mux (s x y : W) : m W := do
  g.xor x (← g.andGate s (← g.xor x y))

/-- Ripple carry with one AND per bit. The majority bit is
`a xor ((a xor b) and (a xor carry))`. -/
def fullAdder (a b carry : W) : m (W × W) := do
  let diff ← g.xor a b
  let sum ← g.xor diff carry
  let next ← g.xor a (← g.andGate diff (← g.xor a carry))
  return (sum, next)

/-- Scan a prefix of a little-endian word, producing one bit and the next
carry at each stage. Each updated bit can be consumed in all later stages. -/
def ripple (step : Nat → W → m (W × W)) (start : Word W × W) : Nat → m (Word W × W)
  | 0 => pure start
  | i+1 => do
    let (out, carry) ← ripple step start i
    let (s, c) ← step i carry
    return (out.setIfInBounds i s, c)

def wireAt (a : Word W) (i : Nat) : W := a.toArray[i]?.getD (g.const false)

def addWide (a b : Word W) : m (Word W × W) :=
  ripple (fun i c => fullAdder g (wireAt g a i) (wireAt g b i) c) (a, g.const false) 254

def constAdder (k : Bool) (a carry : W) : m (W × W) := do
  let s ← g.xor a carry
  let ab ← g.andGate a carry
  if k then return (← g.xor s (g.const true), ← g.xor s ab)
  else return (s, ab)

/-- Reduce a 255-bit candidate known to be less than 2q. Add 2^254-q to its
low word and retain that trial difference exactly when the candidate is ≥ q.
The two carries are mutually exclusive since the candidate is below 2q. -/
def reduce (low : Word W) (high : W) : m (Word W) := do
  let k := 2^254 - ZkGolfPoseidon.modulus
  let (diff, carry) ← ripple (fun i c => constAdder g (k.testBit i) (wireAt g low i) c)
    (low, g.const false) 254
  let take ← g.xor high carry
  Vector.ofFnM fun i => mux g take low[i] diff[i]

def modAdd (a b : Word W) : m (Word W) := do
  let (s, c) ← addWide g a b
  reduce g s c

def shift (a : Word W) : Word W :=
  Vector.ofFn fun i => if h : i.val = 0 then g.const false else a[i.val - 1]'(by omega)

def double (a : Word W) : m (Word W) :=
  reduce g (shift g a) a[253]

def mask (bit : W) (a : Word W) : m (Word W) :=
  Vector.ofFnM fun i => g.andGate bit a[i]

/-- Consume a compile-time fixed number of multiplier bits from most to least significant. -/
def horner (step : Nat → Word W → m (Word W)) (start : Word W) : Nat → m (Word W)
  | 0 => pure start
  | i+1 => do step i (← horner step start i)

/-- Binary Horner multiplication, including the leading bit. -/
def modMul (a b : Word W) : m (Word W) := do
  let start ← mask g b[253] a
  horner (fun i acc => do
    let d ← double g acc
    let term ← mask g (wireAt g b (252 - i)) a
    modAdd g d term) start 253

abbrev boolGates : Gates Id Bool where
  const := id
  xor a b := a ^^ b
  andGate a b := a && b

def prefixValue (bits : Nat → Bool) (n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, 2^i * (bits i).toNat

def value (word : Word Bool) : Nat := prefixValue (wireAt boolGates word) 254

theorem prefixValue_succ (bits : Nat → Bool) (n : Nat) :
    prefixValue bits (n+1) = prefixValue bits n + 2^n * (bits n).toNat :=
  Finset.sum_range_succ _ n

theorem prefixValue_lt (bits : Nat → Bool) (n : Nat) : prefixValue bits n < 2^n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [prefixValue_succ, pow_succ]
    cases bits n <;> simp_all <;> omega

theorem prefixValue_testBit (x n : Nat) : prefixValue x.testBit n = x % 2^n := by
  induction n with
  | zero => simp [prefixValue, Nat.mod_one]
  | succ n ih =>
    rw [prefixValue_succ, ih, Nat.mod_pow_succ]
    congr 2
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : x / 2^n % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : x / 2^n % 2 = 1 <;> simp_all

theorem fullAdder_bool (a b c : Bool) :
    let (s, next) := (fullAdder boolGates a b c).run
    s.toNat + 2 * next.toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem constAdder_bool (k a c : Bool) :
    let (s, next) := (constAdder boolGates k a c).run
    s.toNat + 2 * next.toNat = a.toNat + k.toNat + c.toNat := by
  cases k <;> cases a <;> cases c <;> decide

theorem prefixValue_set (word : Word Bool) (i : Nat) (s : Bool) :
    prefixValue (wireAt boolGates (word.setIfInBounds i s)) i =
    prefixValue (wireAt boolGates word) i := by
  apply Finset.sum_congr rfl
  intro j hj
  have hji : i ≠ j := Nat.ne_of_gt (Finset.mem_range.mp hj)
  simp [wireAt, Vector.toArray_setIfInBounds, hji]

/-- A local full-adder identity lifts to an entire ripple-carry chain. -/
theorem ripple_correct (a b : Nat → Bool) (step : Nat → Bool → Id (Bool × Bool))
    (law : ∀ i c, let (s, next) := (step i c).run
      s.toNat + 2*next.toNat = (a i).toNat + (b i).toNat + c.toNat)
    (start : Word Bool) (n : Nat) (hn : n ≤ 254) :
    let (out, carry) := (ripple step (start, false) n).run
    prefixValue (wireAt boolGates out) n + 2^n * carry.toNat =
      prefixValue a n + prefixValue b n := by
  induction n with
  | zero => simp [ripple, prefixValue, Id.run, pure]
  | succ n ih =>
    let prev := (ripple step (start, false) n).run
    let next := (step n prev.2).run
    change prefixValue (wireAt boolGates (prev.1.setIfInBounds n next.1)) (n+1) +
        2^(n+1) * next.2.toNat = _
    rw [prefixValue_succ, prefixValue_set, prefixValue_succ a, prefixValue_succ b, pow_succ]
    have hi : n < 254 := by omega
    have hbit : wireAt boolGates (prev.1.setIfInBounds n next.1) n = next.1 := by
      simp [wireAt, Vector.toArray_setIfInBounds, hi]
    rw [hbit]
    have hprev := ih (by omega)
    change prefixValue (wireAt boolGates prev.1) n + 2^n * prev.2.toNat = _ at hprev
    have hnxt := law n prev.2
    change next.1.toNat + 2 * next.2.toNat = _ at hnxt
    calc
      _ = prefixValue (wireAt boolGates prev.1) n + 2^n *
          (next.1.toNat + 2 * next.2.toNat) := by ring
      _ = (prefixValue (wireAt boolGates prev.1) n + 2^n * prev.2.toNat) +
          2^n * (a n).toNat + 2^n * (b n).toNat := by rw [hnxt]; ring
      _ = _ := by rw [hprev]; omega

attribute [local irreducible] ripple prefixValue

theorem addWide_correct (a b : Word Bool) :
    let (s, carry) := (addWide boolGates a b).run
    value s + 2^254 * carry.toNat = value a + value b :=
  ripple_correct (wireAt boolGates a) (wireAt boolGates b) _
    (fun i c => fullAdder_bool _ _ c) _ 254 (by decide)

private theorem ofFnM_id {n : Nat} (f : Fin n → Bool) :
    (Vector.ofFnM (m := Id) f).run = Vector.ofFn f :=
  Vector.ofFnM_pure (m := Id) (f := f)

theorem muxWord_bool (low diff : Word Bool) (take : Bool) :
    (Vector.ofFnM (m := Id) (fun i => mux boolGates take low[i] diff[i])).run =
      (if take then diff else low) := by
  apply Eq.trans (ofFnM_id _)
  ext i hi
  rw [Vector.getElem_ofFn]
  cases take
  · change (low[i] ^^ (false && (low[i] ^^ diff[i]))) = low[i]
    simp
  · change (low[i] ^^ (true && (low[i] ^^ diff[i]))) = diff[i]
    cases low[i] <;> cases diff[i] <;> decide

private abbrev R : Nat := 2^254
private abbrev q : Nat := ZkGolfPoseidon.modulus

theorem reduce_correct (low : Word Bool) (high : Bool) (h : value low + R * high.toNat < 2*q) :
    value ((reduce boolGates low high).run) = (value low + R * high.toNat) % q := by
  let k : Nat := R-q
  let t := (ripple (fun i c => constAdder boolGates (k.testBit i) (wireAt boolGates low i) c)
    (low, false) 254).run
  have hq : 0 < q ∧ q < R := by decide
  have hk : k < R := by dsimp [k]; omega
  have ht := ripple_correct (wireAt boolGates low) k.testBit
    (fun i c => constAdder boolGates (k.testBit i) (wireAt boolGates low i) c)
    (fun i c => constAdder_bool _ _ c) low 254 (by decide)
  change value t.1 + R * t.2.toNat = value low + prefixValue k.testBit 254 at ht
  rw [prefixValue_testBit, Nat.mod_eq_of_lt hk] at ht
  have hlow := prefixValue_lt (wireAt boolGates low) 254
  change value low < R at hlow
  have hdiff := prefixValue_lt (wireAt boolGates t.1) 254
  change value t.1 < R at hdiff
  change value ((Vector.ofFnM (m := Id) (fun i => mux boolGates (high ^^ t.2) low[i] t.1[i])).run) = _
  rw [muxWord_bool]
  by_cases hn : value low + R * high.toNat < q
  · rw [Nat.mod_eq_of_lt hn]
    cases high <;> cases hc : t.2 <;> simp_all [k] <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ value low + R * high.toNat), Nat.mod_eq_of_lt (by omega)]
    cases high <;> cases hc : t.2 <;> simp_all [k] <;> omega

theorem modAdd_correct (a b : Word Bool) (ha : value a < q) (hb : value b < q) :
    value ((modAdd boolGates a b).run) = (value a + value b) % q := by
  let s := (addWide boolGates a b).run
  have hs : value s.1 + R * s.2.toNat = value a + value b := addWide_correct a b
  change value ((reduce boolGates s.1 s.2).run) = _
  rw [reduce_correct _ _ (by omega), hs]

theorem wireAt_bool_get (a : Word Bool) (i : Nat) (hi : i < 254) :
    wireAt boolGates a i = a[i] := by
  simp [wireAt, hi]

theorem value_literal (k : Nat) : value (literal boolGates k) = k % R := by
  apply Eq.trans _ (prefixValue_testBit k 254)
  unfold value prefixValue
  apply Finset.sum_congr rfl
  intro i hi
  rw [wireAt_bool_get _ _ (Finset.mem_range.mp hi)]
  simp [literal]

private theorem prefixValue_shift (a : Word Bool) (n : Nat) (hn : n < 254) :
    prefixValue (wireAt boolGates (shift boolGates a)) (n+1) =
      2 * prefixValue (wireAt boolGates a) n := by
  induction n with
  | zero => simp [prefixValue, wireAt, shift, boolGates]
  | succ n ih =>
    rw [prefixValue_succ, ih (by omega), prefixValue_succ (wireAt boolGates a), pow_succ,
      wireAt_bool_get _ _ hn, wireAt_bool_get a n (by omega)]
    simp [shift]
    ring

theorem double_correct (a : Word Bool) (ha : value a < q) :
    value ((double boolGates a).run) = (2 * value a) % q := by
  have ht := prefixValue_shift a 253 (by decide)
  change value (shift boolGates a) = _ at ht
  have he : value (shift boolGates a) + R * a[253].toNat = 2 * value a := by
    rw [ht]
    unfold value
    rw [prefixValue_succ _ 253, wireAt_bool_get _ _ (by decide)]
    dsimp [R]
    ring
  change value ((reduce boolGates (shift boolGates a) a[253]).run) = _
  rw [reduce_correct _ _ (by omega), he]

theorem mask_bool (bit : Bool) (a : Word Bool) :
    (mask boolGates bit a).run = (if bit then a else literal boolGates 0) := by
  apply Eq.trans (ofFnM_id _)
  ext i hi
  cases bit <;> simp [literal]

private theorem prefixValue_mod (bits : Nat → Bool) (n k : Nat) (hk : k ≤ n) :
    prefixValue bits n % 2^k = prefixValue bits k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [prefixValue]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | h
    · exact Nat.mod_eq_of_lt (prefixValue_lt _ _)
    · have hd : 2^k ∣ 2^n := pow_dvd_pow 2 (by omega)
      have hm : 2^k ∣ 2^n * (bits n).toNat := dvd_mul_of_dvd_left hd _
      rw [prefixValue_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, Nat.add_zero, Nat.mod_mod, ih (by omega)]

theorem value_testBit (a : Word Bool) (i : Nat) (hi : i < 254) :
    (value a).testBit i = wireAt boolGates a i := by
  have h : (value a).testBit i = (value a % 2^(i+1)).testBit i := by
    simp [Nat.testBit_mod_two_pow]
  rw [h, value, prefixValue_mod _ 254 _ (by omega), prefixValue_succ]
  have hlow := Nat.testBit_lt_two_pow (prefixValue_lt (wireAt boolGates a) i)
  cases hb : wireAt boolGates a i <;> simp [Nat.add_comm _ (2^i), Nat.testBit_two_pow_add_eq, hlow]

private theorem digit (b i : Nat) :
    b / 2^i = 2 * (b / 2^(i+1)) + (b.testBit i).toNat := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_add_div (b/2^i) 2
  have hb := Nat.mod_lt (b/2^i) (by decide : 0 < 2)
  by_cases h1 : b/2^i % 2 = 1 <;> simp [h1] <;> omega

attribute [local irreducible] reduce double modAdd

private theorem horner_correct (a b top : Nat) (start : Word Bool)
    (step : Nat → Word Bool → Id (Word Bool))
    (hstart : value start = (a * (b / 2^top)) % q)
    (hstep : ∀ i < top, ∀ w, value w < q →
      value ((step i w).run) =
        (2 * value w + a * (b.testBit (top - 1 - i)).toNat) % q)
    (n : Nat) (hn : n ≤ top) :
    value ((horner step start n).run) = (a * (b / 2^(top-n))) % q := by
  induction n with
  | zero => simpa [horner, Id.run, pure] using hstart
  | succ n ih =>
    let w := (horner step start n).run
    have hw := ih (by omega)
    change value w = _ at hw
    change value ((step n w).run) = _
    have hq : 0 < q := by decide
    rw [hstep n (by omega) w (hw ▸ Nat.mod_lt _ hq), hw]
    have hi : top - n = (top - (n+1)) + 1 := by omega
    rw [show top - 1 - n = top - (n+1) by omega, digit b (top-(n+1))]
    rw [← hi]
    rw [← Nat.mod_add_mod (2 * (a * (b / 2^(top-n)) % q)), Nat.mul_mod_mod, Nat.mod_add_mod]
    congr 1
    ring

private theorem masked_value (bit : Bool) (a : Word Bool) :
    value ((mask boolGates bit a).run) = value a * bit.toNat := by
  rw [mask_bool]
  cases bit <;> simp [value_literal]

attribute [local irreducible] horner

theorem modMul_correct (a b : Word Bool) (ha : value a < q) :
    value ((modMul boolGates a b).run) = value a * value b % q := by
  let step := fun i (acc : Word Bool) => do
    let d ← double boolGates acc
    let term ← mask boolGates (wireAt boolGates b (252-i)) a
    modAdd boolGates d term
  let hbit := b[253]
  let start := (mask boolGates hbit a).run
  change value ((horner step start 253).run) = _
  have hq : 0 < q := by decide
  have hleading : value b / 2^253 = hbit.toNat := by
    have h := digit (value b) 253
    have hv : value b < 2^(253+1) := prefixValue_lt _ _
    rw [value_testBit b 253 (by decide), wireAt_bool_get b _ (by decide),
      Nat.div_eq_of_lt hv] at h
    simpa [hbit] using h
  have hs : value start = (value a * (value b / 2^253)) % q := by
    rw [hleading]
    change value ((mask boolGates hbit a).run) = _
    rw [masked_value]
    cases hbit <;> simp [Nat.mod_eq_of_lt ha]
  have hstep : ∀ i < 253, ∀ w, value w < q →
      value ((step i w).run) = (2 * value w + value a * ((value b).testBit (253-1-i)).toNat) % q := by
    intro i hi w hw
    let bit := wireAt boolGates b (252-i)
    let term := (mask boolGates bit a).run
    have ht : value term = value a * bit.toNat := masked_value _ _
    have hterm : value term < q := by rw [ht]; cases bit <;> simp_all
    change value ((modAdd boolGates ((double boolGates w).run) term).run) = _
    rw [modAdd_correct _ _ ((double_correct _ hw) ▸ Nat.mod_lt _ hq) hterm,
      double_correct _ hw, ht, Nat.mod_add_mod, value_testBit b _ (by omega)]
  simpa using horner_correct (value a) (value b) 253 start step hs hstep 253 (by decide)

end Solution.PoseidonBN254GF2.Binary
