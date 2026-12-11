import Solution.PoseidonBN254GF2.Builder

namespace Solution.PoseidonBN254GF2.Builder

open Binary

set_option maxRecDepth 8192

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

theorem adds_horner (step : Nat → Word W → M (Word W)) (start : Word W) (k : Nat)
    (h : ∀ i v, Adds (step i v) k) (n : Nat) : Adds (horner step start n) (n*k) := by
  induction n with
  | zero => rw [horner, Nat.zero_mul]; exact adds_pure _
  | succ n ih =>
    rw [horner, Nat.succ_mul]
    exact adds_bind ih (h n)

theorem adds_mask (w : Nat) (bit : W) (a : Word W) : Adds (mask (gates w) bit a) 254 :=
  adds_ofFn _ 1 fun i => adds_and w bit a[i]

def mulCount := 254 + 253 * (508 + (254 + 762))

theorem adds_modMul (w : Nat) (a b : Word W) :
    Adds (modMul (gates w) a b) mulCount := by
  unfold modMul mulCount
  exact adds_bind (adds_mask _ _ _) fun start => adds_horner _ start _ (fun i acc =>
    adds_bind (adds_double _ _) fun _ => adds_bind (adds_mask _ _ _) fun _ => adds_modAdd _ _ _) 253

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

attribute [local irreducible] mulCount windowCount modAdd modMul windowMulConst

private abbrev scalarOps (w : Nat) := wordOps (gates w)

theorem adds_map3 {A : Type} (f : Fin 3 → M A) (c : Fin 3 → Nat) (h : ∀ i, Adds (f i) (c i)) :
    Adds (map3 f) (c 0 + (c 1 + c 2)) :=
  adds_bind (h 0) fun _ => adds_bind (h 1) fun _ => adds_bind (h 2) fun _ => adds_pure _

def boxCount := mulCount + (mulCount + mulCount)

theorem adds_box (w : Nat) (a : Word W) : Adds (pow5 (scalarOps w) a) boxCount :=
  adds_bind (adds_modMul _ _ _) fun _ => adds_bind (adds_modMul _ _ _) fun _ => adds_modMul _ _ _

def laneCount := windowCount + (windowCount + (windowCount + (762 + 762)))

theorem adds_lane (w : Nat) (j : Fin 3) (s : Vector (Word W) 3) :
    Adds (mixLane (scalarOps w) j s) laneCount :=
  adds_bind (adds_windowMulConst _ _ _) fun _ => adds_bind (adds_windowMulConst _ _ _) fun _ =>
    adds_bind (adds_windowMulConst _ _ _) fun _ => adds_bind (adds_modAdd _ _ _) fun _ => adds_modAdd _ _ _

theorem adds_ark (w n : Nat) (s : Vector (Word W) 3) :
    Adds (ark (scalarOps w) n s) (762 + (762 + 762)) :=
  adds_map3 _ (fun _ => 762) fun _ => adds_modAdd _ _ _

def mixCount := laneCount + (laneCount + laneCount)
def fullCount := boxCount + (boxCount + boxCount) + ((762 + (762 + 762)) + mixCount)
def partialCount := boxCount + (762 + mixCount)

attribute [local irreducible] pow5 mixLane ark

theorem adds_full (w n : Nat) (s : Vector (Word W) 3) :
    Adds (fullRound (scalarOps w) n s) fullCount :=
  adds_bind (adds_map3 _ (fun _ => boxCount) fun _ => adds_box _ _) fun _ =>
    adds_bind (adds_ark _ _ _) fun _ => adds_map3 _ (fun _ => laneCount) fun _ => adds_lane _ _ _

theorem adds_partial (w n : Nat) (s : Vector (Word W) 3) :
    Adds (partialRound (scalarOps w) n s) partialCount :=
  adds_bind (adds_box _ _) fun _ => adds_bind (adds_modAdd _ _ _) fun _ =>
    adds_map3 _ (fun _ => laneCount) fun _ => adds_lane _ _ _

theorem adds_rounds (step : Nat → Vector (Word W) 3 → M (Vector (Word W) 3))
    (k : Nat) (h : ∀ i s, Adds (step i s) k) (stride n offset : Nat) (s : Vector (Word W) 3) :
    Adds (rounds step stride n offset s) (n*k) := by
  induction n generalizing offset s with
  | zero => rw [rounds, Nat.zero_mul]; apply adds_pure
  | succ n ih =>
    rw [rounds, Nat.succ_mul, Nat.add_comm (n*k) k]
    exact adds_bind (h offset s) fun v => ih _ _

def hashCount := (762 + (762 + 762)) + (4 * fullCount + (57 * partialCount + (3 * fullCount +
    ((boxCount + (boxCount + boxCount)) + laneCount))))

theorem adds_hash (w : Nat) (x y : Word W) : Adds (hash (gates w) x y) hashCount :=
  adds_bind (adds_ark _ _ _) fun _ =>
    adds_bind (adds_rounds _ _ (adds_full w) _ _ _ _) fun _ =>
    adds_bind (adds_rounds _ _ (adds_partial w) _ _ _ _) fun _ =>
    adds_bind (adds_rounds _ _ (adds_full w) _ _ _ _) fun _ =>
    adds_bind (adds_map3 _ (fun _ => boxCount) fun _ => adds_box _ _) fun _ =>
    adds_lane _ _ _

theorem count_layout (w : Nat) : (layout w).2.size = hashCount := by
  have h := adds_hash w (Vector.ofFn fun i => .wire i.val)
    (Vector.ofFn fun i => .wire (254+i.val))
  unfold Adds at h
  simpa [layout] using h #[]

theorem hashCount_eq : hashCount = 112513350 := by decide +kernel

end Solution.PoseidonBN254GF2.Builder
