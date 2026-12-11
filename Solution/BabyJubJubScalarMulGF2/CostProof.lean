import Solution.BabyJubJubScalarMulGF2.Builder

namespace Solution.BabyJubJubScalarMulGF2.Builder

open Binary

/-- Count newly emitted rank-one rows, independently of the starting netlist and of all wire values. -/
def Adds {α : Type} (p : M α) (n : Nat) : Prop :=
  ∀ s, (p.run s).2.size = s.size + n

theorem adds_pure {α : Type} (x : α) : Adds (pure x) 0 := fun _ => rfl

theorem adds_bind {α β : Type} {x : M α} {y : α → M β} {a b : Nat}
    (hx : Adds x a) (hy : ∀ v, Adds (y v) b) : Adds (x >>= y) (a+b) := by
  intro s
  change ((y (x.run s).1).run (x.run s).2).2.size = _
  rw [hy, hx, Nat.add_assoc]

theorem adds_and (width : Nat) (x y : W) : Adds ((gates width).andGate x y) 1 :=
  fun _ => Array.size_push _

theorem adds_xor (width : Nat) (x y : W) : Adds ((gates width).xor x y) 0 :=
  fun _ => rfl

attribute [local irreducible] Adds Binary.ripple Vector.ofFnM

theorem adds_mux (w : Nat) (s x y : W) : Adds (mux (gates w) s x y) 1 :=
  adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_and _ _ _) fun _ => adds_xor _ _ _

theorem adds_fullAdder (w : Nat) (a b c : W) : Adds (fullAdder (gates w) a b c) 1 := by
  unfold fullAdder
  exact adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_xor _ _ _) fun _ =>
    adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_and _ _ _) fun _ =>
    adds_bind (adds_xor _ _ _) fun _ => adds_pure _

theorem adds_constAdder (w : Nat) (b : Bool) (a c : W) : Adds (constAdder (gates w) b a c) 1 := by
  cases b
  · exact adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_and _ _ _) fun _ => adds_pure _
  · exact adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_and _ _ _) fun _ =>
      adds_bind (adds_xor _ _ _) fun _ => adds_bind (adds_xor _ _ _) fun _ => adds_pure _

theorem adds_ripple (step : Nat → W → M (W × W)) (init : Word W × W)
    (h : ∀ i c, Adds (step i c) 1) (n : Nat) : Adds (ripple step init n) n := by
  induction n with
  | zero => rw [ripple]; exact adds_pure _
  | succ i ih =>
    rw [ripple]
    exact adds_bind ih fun prev => adds_bind (h i prev.2) fun _ => adds_pure _

theorem adds_ofFn {n : Nat} {α : Type} (f : Fin n → M α) (k : Nat)
    (h : ∀ i, Adds (f i) k) : Adds (Vector.ofFnM f) (n*k) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero, Nat.zero_mul]; apply adds_pure
  | succ n ih =>
    rw [Vector.ofFnM_succ, Nat.succ_mul]
    exact adds_bind (ih _ fun i => h i.castSucc) fun _ => adds_bind (h _) fun _ => adds_pure _

theorem adds_reduce (w : Nat) (a : Word W) (c : W) : Adds (reduce (gates w) a c) 508 := by
  unfold reduce
  exact adds_bind (adds_ripple _ _ (fun _ _ => adds_constAdder _ _ _ _) _) fun _ =>
    adds_bind (adds_xor _ _ _) fun _ => adds_ofFn _ 1 (fun _ => adds_mux _ _ _ _)

theorem adds_modAdd (w : Nat) (a b : Word W) : Adds (modAdd (gates w) a b) 762 :=
  adds_bind (adds_ripple _ _ (fun _ _ => adds_fullAdder _ _ _ _) _) fun _ => adds_reduce _ _ _

theorem adds_double (w : Nat) (a : Word W) : Adds (double (gates w) a) 508 := adds_reduce _ _ _

theorem adds_mask (w : Nat) (bit : W) (a : Word W) : Adds (mask (gates w) bit a) 254 :=
  adds_ofFn _ 1 fun i => adds_and w bit a[i]

/-- A complete binary decoder has one AND for each internal node. The two
child words are combined bitwise with free XORs. -/
theorem adds_windowTree (w : Nat) (table : Nat → Nat) (a : Word W) (offset depth base : Nat)
    (enabled : W) :
    Adds (windowTree (gates w) table a offset depth base enabled) (2^depth - 1) := by
  induction depth generalizing base enabled with
  | zero => exact adds_pure _
  | succ d ih =>
    rw [windowTree]
    have hp := Nat.two_pow_pos d
    rw [show 2^(d+1)-1 = 1 + (0 + ((2^d-1) + ((2^d-1) + 254*0))) by
      rw [pow_succ]; omega]
    exact adds_bind (adds_and _ _ _) fun _ => adds_bind (adds_xor _ _ _) fun _ =>
      adds_bind (ih _ _) fun _ => adds_bind (ih _ _) fun _ =>
      adds_ofFn _ 0 fun _ => adds_xor _ _ _

theorem adds_windowTerm (w k : Nat) (a : Word W) (i : Nat) :
    Adds (windowTerm (gates w) k a i) 255 :=
  adds_windowTree _ _ _ _ 8 _ _

theorem adds_windowSum (w k : Nat) (a : Word W) (n : Nat) :
    Adds (windowSum (gates w) k a n) (255 + n * (255 + 762)) := by
  induction n with
  | zero => exact adds_windowTerm _ _ _ _
  | succ n ih =>
    rw [windowSum, Nat.succ_mul, ← Nat.add_assoc]
    exact adds_bind ih fun _ => adds_bind (adds_windowTerm _ _ _ _) fun _ => adds_modAdd _ _ _

/-- Each byte takes 255 ANDs to decode. Adding its residue costs 762 more. -/
def windowCount := 32 * 255 + 31 * 762

theorem adds_windowMulConst (w k : Nat) (a : Word W) :
    Adds (windowMulConst (gates w) k a) windowCount :=
  adds_windowSum w k a 31

theorem adds_subStep (w : Nat) (a b : Word W) (i : Nat) (c : W) :
    Adds (subStep (gates w) a b i c) 1 :=
  adds_bind (adds_xor _ _ _) fun _ => adds_fullAdder _ _ _ _

/-- The borrow ripple and the masked add-back, 254 ANDs each. -/
theorem adds_modSub (w : Nat) (a b : Word W) : Adds (modSub (gates w) a b) 508 :=
  adds_bind (adds_ripple _ _ (adds_subStep w a b) _) fun _ =>
    adds_bind (adds_xor _ _ _) fun _ =>
    adds_bind (adds_ripple _ _ (fun _ _ => adds_fullAdder _ _ _ _) _) fun _ => adds_pure _

theorem adds_select (w : Nat) (s : W) (a b : Word W) : Adds (select (gates w) s a b) 254 :=
  adds_ofFn _ 1 fun _ => adds_mux _ _ _ _

theorem adds_iterateM {σ : Type} (step : Nat → σ → M σ) (start : σ) (k : Nat)
    (h : ∀ i v, Adds (step i v) k) (n : Nat) : Adds (iterateM step start n) (n*k) := by
  induction n with
  | zero => rw [iterateM, Nat.zero_mul]; exact adds_pure _
  | succ n ih =>
    rw [iterateM, Nat.succ_mul]
    exact adds_bind ih (h n)

theorem adds_addWide (w : Nat) (a b : Word W) : Adds (addWide (gates w) a b) 254 :=
  adds_ripple _ _ (fun _ _ => adds_fullAdder _ _ _ _) _

theorem adds_schoolStep (w : Nat) (a b : Word W) (i : Nat) (st : Word W × Word W) :
    Adds (schoolStep (gates w) a b i st) (254 + 254) :=
  adds_bind (adds_mask _ _ _) fun _ => adds_bind (adds_addWide _ _ _) fun _ => adds_pure _

theorem adds_schoolProduct (w : Nat) (a b : Word W) :
    Adds (schoolProduct (gates w) a b) (254 + 253 * (254 + 254)) :=
  adds_bind (adds_mask _ _ _) fun _ =>
    adds_iterateM _ _ _ (fun _ _ => adds_schoolStep _ _ _ _ _) 253

/-- 254 masks, 253 window additions, then the fold: `windowCount + 508 + 762`. 161,830 in all. -/
def schoolCount := (254 + 253 * (254 + 254)) + (windowCount + (508 + 762))

theorem adds_mulSchool (w : Nat) (a b : Word W) :
    Adds (mulSchool (gates w) a b) schoolCount := by
  unfold mulSchool schoolCount
  exact adds_bind (adds_schoolProduct _ _ _) fun _ =>
    adds_bind (adds_windowMulConst _ _ _) fun _ =>
    adds_bind (adds_reduce _ _ _) fun _ => adds_modAdd _ _ _

attribute [local irreducible] schoolCount windowCount modAdd modSub mulSchool windowMulConst
  double select

private abbrev ops (w : Nat) := wordOps (gates w)

/-- Every product by the base point costs `c`. -/
structure BaseCost (base : BaseOps M (Word W)) (c : Nat) : Prop where
  mulX : ∀ a, Adds (base.mulX a) c
  mulY : ∀ a, Adds (base.mulY a) c
  mulSum : ∀ a, Adds (base.mulSum a) c
  mulDT : ∀ a, Adds (base.mulDT a) c

theorem varBase_cost (w : Nat) (x y sum dxy : Word W) :
    BaseCost (varBase (ops w) x y sum dxy) schoolCount where
  mulX _ := adds_mulSchool _ _ _
  mulY _ := adds_mulSchool _ _ _
  mulSum _ := adds_mulSchool _ _ _
  mulDT _ := adds_mulSchool _ _ _

/-- Eight products, one constant product, two additions, four subtractions and a doubling. -/
def dblCount := schoolCount + (schoolCount + (schoolCount + (508 + (windowCount + (762 +
  (schoolCount + (508 + (508 + (762 + (508 + (508 + (schoolCount + (schoolCount +
  (schoolCount + (schoolCount + 0)))))))))))))))

theorem adds_dbl (w : Nat) (P : Proj (Word W)) : Adds (dbl (ops w) P) dblCount :=
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ =>
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_double _ _) fun _ =>
  adds_bind (adds_windowMulConst _ _ _) fun _ => adds_bind (adds_modAdd _ _ _) fun _ =>
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_modSub _ _ _) fun _ =>
  adds_bind (adds_modSub _ _ _) fun _ => adds_bind (adds_modAdd _ _ _) fun _ =>
  adds_bind (adds_modSub _ _ _) fun _ => adds_bind (adds_modSub _ _ _) fun _ =>
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ =>
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ => adds_pure _

/-- Four products by the base, three general products, one constant product, two additions
and four subtractions. -/
def maddCount (c : Nat) := c + (c + (c + (762 + (c + (508 + (508 + (508 + (762 +
  (windowCount + (508 + (schoolCount + (schoolCount + (schoolCount + 0)))))))))))))

theorem adds_madd (w : Nat) {base : BaseOps M (Word W)} {c : Nat} (hb : BaseCost base c)
    (P : ExtPt (Word W)) : Adds (madd (ops w) base P) (maddCount c) :=
  adds_bind (hb.mulX _) fun _ => adds_bind (hb.mulY _) fun _ =>
  adds_bind (hb.mulDT _) fun _ => adds_bind (adds_modAdd _ _ _) fun _ =>
  adds_bind (hb.mulSum _) fun _ => adds_bind (adds_modSub _ _ _) fun _ =>
  adds_bind (adds_modSub _ _ _) fun _ => adds_bind (adds_modSub _ _ _) fun _ =>
  adds_bind (adds_modAdd _ _ _) fun _ => adds_bind (adds_windowMulConst _ _ _) fun _ =>
  adds_bind (adds_modSub _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ =>
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ => adds_pure _

def stepCount (c : Nat) := dblCount + (maddCount c + (254 + (254 + (254 + 0))))

attribute [local irreducible] dblCount maddCount

theorem adds_ladderStep (w : Nat) {base : BaseOps M (Word W)} {c : Nat} (hb : BaseCost base c)
    (bit : W) (P : Proj (Word W)) : Adds (ladderStep (ops w) base bit P) (stepCount c) :=
  adds_bind (adds_dbl _ _) fun _ => adds_bind (adds_madd _ hb _) fun _ =>
  adds_bind (adds_select _ _ _ _) fun _ => adds_bind (adds_select _ _ _ _) fun _ =>
  adds_bind (adds_select _ _ _ _) fun _ => adds_pure _

attribute [local irreducible] stepCount

theorem adds_ladder (w : Nat) {base : BaseOps M (Word W)} {c : Nat} (hb : BaseCost base c)
    (bits : Nat → W) : ∀ (is : List Nat) (P : Proj (Word W)),
      Adds (ladder (ops w) base bits is P) (is.length * stepCount c)
  | [], _ => by
    rw [ladder, List.length_nil, Nat.zero_mul]
    exact adds_pure _
  | i :: is, P => by
    rw [ladder, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact adds_bind (adds_ladderStep w hb (bits i) P) fun acc => adds_ladder w hb bits is acc

/-- One squaring per listed bit and one more product per set bit. -/
def chainCount : List Bool → Nat
  | [] => 0
  | false :: bs => schoolCount + chainCount bs
  | true :: bs => schoolCount + (schoolCount + chainCount bs)

theorem adds_powChain (w : Nat) (z : Word W) :
    ∀ (bs : List Bool) (acc : Word W), Adds (powChain (ops w) z bs acc) (chainCount bs)
  | [], _ => adds_pure _
  | false :: bs, acc => by
    rw [powChain, chainCount]
    exact adds_bind (adds_mulSchool _ _ _) fun sq => adds_powChain w z bs sq
  | true :: bs, acc => by
    rw [powChain, chainCount]
    exact adds_bind (adds_mulSchool _ _ _) fun _ =>
      adds_bind (adds_mulSchool _ _ _) fun next => adds_powChain w z bs next

def affineCount (bs : List Bool) := chainCount bs + (schoolCount + (schoolCount + 0))

theorem adds_affine (w : Nat) (bs : List Bool) (P : Proj (Word W)) :
    Adds (affine (ops w) bs P) (affineCount bs) :=
  adds_bind (adds_powChain _ _ _ _) fun _ => adds_bind (adds_mulSchool _ _ _) fun _ =>
    adds_bind (adds_mulSchool _ _ _) fun _ => adds_pure _

def scalarMulCount (is : List Nat) (bs : List Bool) (c : Nat) :=
  is.length * stepCount c + affineCount bs

theorem adds_scalarMulWith (w : Nat) (is : List Nat) (bs : List Bool)
    {base : BaseOps M (Word W)} {c : Nat} (hb : BaseCost base c) (bits : Nat → W) :
    Adds (scalarMulWith (ops w) is bs base bits) (scalarMulCount is bs c) :=
  adds_bind (adds_ladder w hb bits is _) fun _ => adds_affine _ _ _

def varCount (is : List Nat) (bs : List Bool) :=
  schoolCount + (windowCount + (762 + scalarMulCount is bs schoolCount))

theorem adds_scalarMulVar (w : Nat) (is : List Nat) (bs : List Bool) (bits : Nat → W)
    (x y : Word W) : Adds (scalarMulVar (ops w) is bs bits x y) (varCount is bs) :=
  adds_bind (adds_mulSchool _ _ _) fun _ => adds_bind (adds_windowMulConst _ _ _) fun _ =>
    adds_bind (adds_modAdd _ _ _) fun _ => adds_scalarMulWith _ _ _ (varBase_cost _ _ _ _ _) _

/-- The variable-base layout's exact AND count. -/
def layoutCount := varCount (List.range 254).reverse invBits

theorem count_layout (w : Nat) : (layout w).2.size = layoutCount := by
  have h := adds_scalarMulVar w (List.range 254).reverse invBits
    (wireAt (gates w) (Vector.ofFn fun i => .wire i.val)) (Vector.ofFn fun i => .wire (254 + i.val))
    (Vector.ofFn fun i => .wire (508 + i.val))
  unfold Adds at h
  have h₀ := h #[]
  rw [Array.size_empty, Nat.zero_add] at h₀
  exact h₀

theorem layoutCount_eq : layoutCount = 696698188 := by decide +kernel

end Solution.BabyJubJubScalarMulGF2.Builder
