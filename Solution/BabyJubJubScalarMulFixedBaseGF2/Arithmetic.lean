import Challenge.Specs.BabyJubJub

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Binary

/-- The BN254 scalar field, which is BabyJubJub's base field. A plain definition keeps
tactics from unfolding the 254-bit literal. -/
def modulus : Nat := Specs.BabyJubJub.q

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
  let k := 2^254 - modulus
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

/-- One full adder of `a + ¬b + carry`; the complement is a free XOR. -/
def subStep (a b : Word W) (i : Nat) (carry : W) : m (W × W) := do
  let nb ← g.xor (wireAt g b i) (g.const true)
  fullAdder g (wireAt g a i) nb carry

/-- `q` where `borrow` is set and zero elsewhere. Every bit is `borrow` or a constant, so
it costs no gates. -/
def maskedModulus (borrow : W) : Word W :=
  Vector.ofFn fun i => if modulus.testBit i then borrow else g.const false

/-- `a - b` for canonical words: `a + ¬b + 1` borrows exactly when `a < b`, and the borrow
adds `q` back. Both passes are ripple adders, so this is cheaper than `modAdd`. -/
def modSub (a b : Word W) : m (Word W) := do
  let (diff, carry) ← ripple (subStep g a b) (a, g.const true) 254
  let borrow ← g.xor carry (g.const true)
  let (out, _) ← addWide g diff (maskedModulus g borrow)
  return out

/-- Bitwise `if s then a else b`. -/
def select (s : W) (a b : Word W) : m (Word W) :=
  Vector.ofFnM fun i => mux g s b[i] a[i]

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
theorem ripple_correct_from (a b : Nat → Bool) (step : Nat → Bool → Id (Bool × Bool))
    (law : ∀ i c, let (s, next) := (step i c).run
      s.toNat + 2*next.toNat = (a i).toNat + (b i).toNat + c.toNat)
    (start : Word Bool) (c₀ : Bool) (n : Nat) (hn : n ≤ 254) :
    let (out, carry) := (ripple step (start, c₀) n).run
    prefixValue (wireAt boolGates out) n + 2^n * carry.toNat =
      prefixValue a n + prefixValue b n + c₀.toNat := by
  induction n with
  | zero => simp [ripple, prefixValue, Id.run, pure]
  | succ n ih =>
    let prev := (ripple step (start, c₀) n).run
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

theorem ripple_correct (a b : Nat → Bool) (step : Nat → Bool → Id (Bool × Bool))
    (law : ∀ i c, let (s, next) := (step i c).run
      s.toNat + 2*next.toNat = (a i).toNat + (b i).toNat + c.toNat)
    (start : Word Bool) (n : Nat) (hn : n ≤ 254) :
    let (out, carry) := (ripple step (start, false) n).run
    prefixValue (wireAt boolGates out) n + 2^n * carry.toNat =
      prefixValue a n + prefixValue b n := by
  simpa using ripple_correct_from a b step law start false n hn

theorem prefixValue_not (bits : Nat → Bool) (n : Nat) :
    prefixValue (fun i => !bits i) n + prefixValue bits n + 1 = 2^n := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [prefixValue_succ, prefixValue_succ, pow_succ]
    cases bits n <;> simp <;> omega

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
private abbrev q : Nat := modulus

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

theorem value_lt (a : Word Bool) : value a < R := prefixValue_lt _ _

theorem value_testBit_all (a : Word Bool) (i : Nat) :
    (value a).testBit i = wireAt boolGates a i := by
  by_cases hi : i < 254
  · exact value_testBit a i hi
  · have hlt : value a < 2^i :=
      lt_of_lt_of_le (value_lt a) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [wireAt, hi]

/-- A Boolean word is determined by its value. -/
theorem value_inj {u v : Word Bool} (h : value u = value v) : u = v := by
  ext i hi
  rw [← wireAt_bool_get u i hi, ← wireAt_bool_get v i hi, ← value_testBit u i hi,
    ← value_testBit v i hi, h]

theorem select_bool (s : Bool) (a b : Word Bool) :
    (select boolGates s a b).run = if s then a else b :=
  muxWord_bool b a s

private theorem maskedModulus_value (borrow : Bool) :
    value (maskedModulus boolGates borrow) = if borrow then q else 0 := by
  have h : maskedModulus boolGates borrow = literal boolGates (if borrow then q else 0) := by
    ext i hi
    cases borrow <;> simp [maskedModulus, literal]
  rw [h, value_literal]
  cases borrow
  · rfl
  · exact Nat.mod_eq_of_lt (by decide)

private theorem subStep_law (a b : Word Bool) (i : Nat) (c : Bool) :
    let (s, next) := (subStep boolGates a b i c).run
    s.toNat + 2 * next.toNat =
      (wireAt boolGates a i).toNat + (!wireAt boolGates b i).toNat + c.toNat := by
  change (let (s, next) := (fullAdder boolGates (wireAt boolGates a i)
    (wireAt boolGates b i ^^ true) c).run; s.toNat + 2 * next.toNat = _)
  generalize wireAt boolGates a i = x
  generalize wireAt boolGates b i = y
  cases x <;> cases y <;> cases c <;> decide

theorem modSub_correct (a b : Word Bool) (ha : value a < q) (hb : value b < q) :
    value ((modSub boolGates a b).run) = (value a + q - value b) % q := by
  let t := (ripple (subStep boolGates a b) (a, true) 254).run
  have ht := ripple_correct_from (wireAt boolGates a) (fun i => !wireAt boolGates b i)
    (subStep boolGates a b) (subStep_law a b) a true 254 (by decide)
  change value t.1 + R * t.2.toNat =
    value a + prefixValue (fun i => !wireAt boolGates b i) 254 + 1 at ht
  have hnot := prefixValue_not (wireAt boolGates b) 254
  change prefixValue (fun i => !wireAt boolGates b i) 254 + value b + 1 = R at hnot
  let s := (addWide boolGates t.1 (maskedModulus boolGates (t.2 ^^ true))).run
  have hs : value s.1 + R * s.2.toNat =
      value t.1 + value (maskedModulus boolGates (t.2 ^^ true)) := addWide_correct _ _
  change value s.1 = _
  rw [maskedModulus_value] at hs
  have hs1 := value_lt s.1
  have ht1 := value_lt t.1
  have hq : q < R := by decide
  cases hc : t.2 <;> cases hc' : s.2 <;> simp only [hc, hc', Bool.toNat_false,
    Bool.toNat_true, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
    if_true, if_false] at ht hs
  · omega
  · have hv : value s.1 = value a + q - value b := by omega
    rw [hv, Nat.mod_eq_of_lt (by omega)]
  · have hv : value s.1 = value a - value b := by omega
    rw [hv, show value a + q - value b = value a - value b + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · omega

end Solution.BabyJubJubScalarMulFixedBaseGF2.Binary
