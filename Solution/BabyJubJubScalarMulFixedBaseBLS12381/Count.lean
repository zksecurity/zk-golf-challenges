import Solution.BabyJubJubScalarMulFixedBaseBLS12381.LimbCost

/-! Exact operation counts, inferred bottom-up over the schedule. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Cost

open Challenge.CostR1CS
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.LimbCost

/-- A circuit's count is independent of the starting offset. The output parameter
lets Lean infer the sum of the certified counts in straight-line code. -/
class HasCost {α : Type} (c : Circuit Host α) (cost : outParam Count) : Prop where
  count : CostIs c cost

instance {α : Type} (x : α) : HasCost (pure x : Circuit Host α) Count.zero :=
  ⟨CostIs.pure _⟩

instance {α β : Type} {x : Circuit Host α} {f : α → Circuit Host β} {c d : Count}
    [HasCost x c] [∀ a, HasCost (f a) d] : HasCost (x >>= f) (c + d) :=
  ⟨CostIs.bind HasCost.count (fun _ => HasCost.count)⟩

theorem equalityCost (x y : Wire) : CostIs (x === y) ⟨0, 1⟩ := by
  show CostIs (Expression.assertEquals x y) ⟨0, 1⟩
  unfold Expression.assertEquals
  let _ : ProvableType (ProvablePair field field) := ProvablePair.instance
  refine CostIs.assertion (K := ⟨0, 1⟩) fun n => ?_
  show operationCount ((Gadgets.Equality.main (M := field) (x, y)).operations n) = _
  unfold Gadgets.Equality.main
  simpa using (CostIs.forEach (m := 1) (fun a k => CostIs.assertZero _ k) n)

instance (x y : Wire) : HasCost (x === y) ⟨0, 1⟩ := ⟨equalityCost x y⟩

instance (e : Witgen.FExpr Host) : HasCost (Circuit.witnessField e) ⟨1, 0⟩ :=
  ⟨CostIs.witnessField e⟩

instance (ir : Witgen.WitgenIR Host 4) : HasCost (witnessIR (fields 4) ir) ⟨4, 0⟩ :=
  ⟨CostIs.witnessIR (fields 4) ir⟩

instance (x : Wire) : HasCost (Gadgets.toBits 254 (by decide) x) ⟨254, 255⟩ :=
  ⟨costIs_toBits_sub 254 _ x⟩

instance (x : Word) : HasCost (assertion (Normalize.circuit params) x) ⟨256, 260⟩ :=
  ⟨costIs_assertion_normalize params x⟩

instance (x : Var (LessThan.Inputs 4) Host) :
    HasCost (assertion (LessThan.circuit params) x) ⟨264, 269⟩ :=
  ⟨costIs_assertion_lessThan params x⟩

instance unpackCost (x : Wire) : HasCost (unpack x) ⟨254, 255⟩ := by
  unfold unpack
  infer_instance

instance addCost (x y : Wire) : HasCost (add x y) ⟨256, 257⟩ := by
  constructor
  unfold add
  refine CostIs.bind (K₂ := ⟨255, 257⟩) (CostIs.witnessField (F := Host) _) fun c => ?_
  refine CostIs.bind (K₂ := ⟨255, 256⟩) (equalityCost _ _) fun _ => ?_
  refine CostIs.bind (K₂ := ⟨254, 256⟩) (CostIs.witnessField (F := Host) _) fun d => ?_
  refine CostIs.bind (K₂ := ⟨254, 255⟩) (equalityCost _ _) fun _ => ?_
  exact CostIs.bind (costIs_toBits_sub 254 _ _) (fun _ => CostIs.pure _)

instance subCost (x y : Wire) : HasCost (sub x y) ⟨256, 257⟩ := by
  constructor
  unfold sub
  refine CostIs.bind (K₂ := ⟨255, 257⟩) (CostIs.witnessField (F := Host) _) fun c => ?_
  refine CostIs.bind (K₂ := ⟨255, 256⟩) (equalityCost _ _) fun _ => ?_
  refine CostIs.bind (K₂ := ⟨254, 256⟩) (CostIs.witnessField (F := Host) _) fun d => ?_
  refine CostIs.bind (K₂ := ⟨254, 255⟩) (equalityCost _ _) fun _ => ?_
  exact CostIs.bind (costIs_toBits_sub 254 _ _) (fun _ => CostIs.pure _)

instance mulCost (x y : Word) : HasCost (mul x y) ⟨1306, 1319⟩ :=
  ⟨costIs_sub_mulMod params _⟩

instance (b s t : Wire) : HasCost (muxLimb b s t) ⟨1, 1⟩ := by
  unfold muxLimb
  infer_instance

instance selectCost (b : Wire) (s t : Word) : HasCost (select b s t) ⟨4, 4⟩ := by
  unfold select
  infer_instance

instance (x : Wire) : HasCost (isZero x) ⟨2, 2⟩ := by
  unfold isZero
  infer_instance

instance (prog : Witgen.M Host (Witgen.VExpr Host 4)) :
    HasCost (witnessVectorProgram 4 prog) ⟨4, 0⟩ :=
  ⟨CostIs.witnessProgramVec 4 prog⟩

instance (a b : Word) : HasCost (MulMod.witnessedMul a b) ⟨16, 16⟩ :=
  ⟨costIs_witnessedMul a b⟩

instance (x : Var (EqViaCarries.Inputs 4) Host) :
    HasCost (assertion (EqViaCarries.circuit params) x) ⟨490, 498⟩ :=
  ⟨costIs_assertion_eqViaCarries params x⟩

instance productCheckCost (a b r : Word) : HasCost (productCheck a b r) ⟨782, 790⟩ := by
  unfold productCheck
  infer_instance

set_option synthInstance.maxSize 512 in
instance divCost (num den : Wire) : HasCost (div num den) ⟨1817, 1832⟩ := by
  unfold div
  infer_instance

private theorem proj_add : arithmetic.add = add := rfl
private theorem proj_sub : arithmetic.sub = sub := rfl
private theorem proj_mul : arithmetic.mul = mul := rfl
private theorem proj_div : arithmetic.div = div := rfl
private theorem proj_select : arithmetic.select = select := rfl

set_option synthInstance.maxSize 512 in
instance edwardsAddCost (P Q : Word × Word) :
    HasCost (Schedule.edwardsAdd arithmetic P Q) ⟨13800, 13925⟩ := by
  unfold Schedule.edwardsAdd
  simp only [proj_add, proj_sub, proj_mul, proj_div]
  infer_instance

set_option synthInstance.maxSize 512 in
instance edwardsDoubleCost (P : Word × Word) :
    HasCost (Schedule.edwardsDouble arithmetic P) ⟨12494, 12606⟩ := by
  unfold Schedule.edwardsDouble
  simp only [proj_add, proj_sub, proj_mul, proj_div]
  infer_instance

instance stepCost (P acc : Word × Word) (b : Wire) :
    HasCost (Schedule.step arithmetic P acc b) ⟨26302, 26539⟩ := by
  unfold Schedule.step
  simp only [proj_select]
  infer_instance

def repeatCount (k : Count) : Nat → Count
  | 0 => Count.zero
  | n+1 => k + repeatCount k n

theorem repeatCount_eq (k : Count) (n : Nat) :
    repeatCount k n = ⟨n * k.allocations, n * k.constraints⟩ := by
  induction n with
  | zero => simp [repeatCount, Count.zero]
  | succ n ih =>
    rw [repeatCount, ih]
    show (⟨_, _⟩ : Count) = _
    congr 1 <;> ring

theorem foldCost {α β : Type} (body : β → α → Circuit Host β) (xs : List α)
    (init : β) {k : Count} (h : ∀ s i, CostIs (body s i) k) :
    CostIs (xs.foldlM body init) (repeatCount k xs.length) := by
  induction xs generalizing init with
  | nil => exact CostIs.pure _
  | cons x xs ih => exact CostIs.bind (h _ _) (fun s => ih s)

instance runCost (bits : Vector Wire 254) (P : Word × Word) :
    HasCost (Schedule.run arithmetic bits.toList.reverse P) ⟨6680708, 6740906⟩ := by
  constructor
  have h := foldCost (fun acc b => Schedule.step arithmetic P acc b) bits.toList.reverse
    (arithmetic.constLimbs 0, arithmetic.constLimbs 1) (fun s i => (stepCost P s i).count)
  rw [List.length_reverse, Vector.length_toList, repeatCount_eq] at h
  exact h

instance scalarMulCost (k : Wire) (P : Word × Word) :
    HasCost (scalarMul k P) ⟨6680962, 6741161⟩ := by
  unfold scalarMul
  infer_instance

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Cost
