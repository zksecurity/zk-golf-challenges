import Solution.PoseidonBN254BLS12381.LimbCost

namespace Solution.PoseidonBN254BLS12381.Baseline.Cost

open Challenge.CostR1CS
open Challenge.Instances.PoseidonBN254BLS12381.Interface
open Solution.PoseidonBN254BLS12381.LimbCost

/-- A circuit's count is independent of the starting offset. The output parameter
lets Lean infer the sum of the certified counts in straight-line code. -/
private class HasCost {α : Type} (c : Circuit Host α) (cost : outParam Count) : Prop where
  count : CostIs c cost

private instance {α : Type} (x : α) : HasCost (pure x : Circuit Host α) Count.zero :=
  ⟨CostIs.pure _⟩

private instance {α β : Type} {x : Circuit Host α} {f : α → Circuit Host β} {c d : Count}
    [HasCost x c] [∀ a, HasCost (f a) d] : HasCost (x >>= f) (c + d) :=
  ⟨CostIs.bind HasCost.count (fun _ => HasCost.count)⟩

private theorem proj_unpack : arithmetic.unpack = unpack := rfl
private theorem proj_add : arithmetic.add = add := rfl

private instance unpackCost (x : Wire) : HasCost (unpack x) ⟨254, 255⟩ := by
  constructor
  unfold unpack
  exact CostIs.bind (costIs_toBits_sub 254 _ x) (fun _ => CostIs.pure _)

private theorem equalityCost (x y : Wire) : CostIs (x === y) ⟨0, 1⟩ := by
  show CostIs (Expression.assertEquals x y) ⟨0, 1⟩
  unfold Expression.assertEquals
  letI : ProvableType (ProvablePair field field) := ProvablePair.instance
  refine CostIs.assertion (K := ⟨0, 1⟩) fun n => ?_
  show operationCount ((Gadgets.Equality.main (M := field) (x, y)).operations n) = _
  unfold Gadgets.Equality.main
  simpa using (CostIs.forEach (m := 1) (fun a k => CostIs.assertZero _ k) n)

private instance (x y : Wire) : HasCost (add x y) ⟨256, 257⟩ := by
  constructor
  unfold add
  refine CostIs.bind (K₂ := ⟨255, 257⟩) (CostIs.witnessField (F := Host) _) fun c => ?_
  refine CostIs.bind (K₂ := ⟨255, 256⟩) (equalityCost _ _) fun _ => ?_
  refine CostIs.bind (K₂ := ⟨254, 256⟩) (CostIs.witnessField (F := Host) _) fun d => ?_
  refine CostIs.bind (K₂ := ⟨254, 255⟩) (equalityCost _ _) fun _ => ?_
  exact CostIs.bind (costIs_toBits_sub 254 _ _) (fun _ => CostIs.pure _)

private instance (x y : Word) : HasCost (mulWords x y) ⟨1306, 1319⟩ := by
  constructor
  unfold mulWords
  exact CostIs.bind (costIs_sub_mulMod params _) (fun _ => CostIs.pure _)

private instance (x : Wire) : HasCost (Schedule.fifth arithmetic x) ⟨4680, 4722⟩ := by
  unfold Schedule.fifth arithmetic
  infer_instance

private instance columnCost (s : Vector Word 3) (i : Fin 3) :
    HasCost (Schedule.mixColumn arithmetic s i) ⟨4430, 4471⟩ := by
  unfold Schedule.mixColumn arithmetic
  infer_instance

private instance (s : Schedule.State Wire) :
    HasCost (Schedule.mix arithmetic s) ⟨14052, 14178⟩ := by
  unfold Schedule.mix
  simp only [proj_unpack]
  infer_instance

private instance arkCost (o : Nat) (s : Schedule.State Wire) :
    HasCost (Schedule.ark arithmetic o s) ⟨768, 771⟩ := by
  unfold Schedule.ark arithmetic
  infer_instance

private instance boxCost (s : Schedule.State Wire) :
    HasCost (Schedule.fullSbox arithmetic s) ⟨14040, 14166⟩ := by
  unfold Schedule.fullSbox
  infer_instance

private instance (o : Nat) (s : Schedule.State Wire) :
    HasCost (Schedule.fullRound arithmetic o s) ⟨28860, 29115⟩ := by
  unfold Schedule.fullRound
  infer_instance

private instance (o : Nat) (s : Schedule.State Wire) :
    HasCost (Schedule.partialRound arithmetic o s) ⟨18988, 19157⟩ := by
  unfold Schedule.partialRound
  simp only [proj_add]
  infer_instance

private def repeatCount (k : Count) : Nat → Count
  | 0 => Count.zero
  | n+1 => k + repeatCount k n

private instance foldCost {α β : Type} (body : β → α → Circuit Host β) (xs : List α)
    (init : β) {k : Count} [∀ s i, HasCost (body s i) k] :
    HasCost (xs.foldlM body init) (repeatCount k xs.length) := by
  induction xs generalizing init with
  | nil => exact ⟨CostIs.pure _⟩
  | cons x xs ih =>
    exact ⟨CostIs.bind HasCost.count (fun s => (ih s).count)⟩

private instance fullRoundsCost (start n : Nat) (s : Schedule.State Wire) :
    HasCost ((List.range n).foldlM (fun s i => Schedule.fullRound arithmetic (start + 3*i) s) s)
      (repeatCount ⟨28860, 29115⟩ n) := by
  simpa only [List.length_range] using
    (foldCost (fun s i => Schedule.fullRound arithmetic (start + 3*i) s) (List.range n) s)

private instance partialRoundsCost (n : Nat) (s : Schedule.State Wire) :
    HasCost ((List.range n).foldlM (fun s i => Schedule.partialRound arithmetic (15 + i) s) s)
      (repeatCount ⟨18988, 19157⟩ n) := by
  simpa only [List.length_range] using
    (foldCost (fun s i => Schedule.partialRound arithmetic (15 + i) s) (List.range n) s)

theorem mainCost : circuitCost Baseline.main ⟨1304336, 1315927⟩ := by
  intro input
  unfold Baseline.main Schedule.run
  refine CostIs.bind (K₂ := ⟨1303568, 1315156⟩) (arkCost _ _).count fun s => ?_
  refine CostIs.bind (K₂ := ⟨1188128, 1198696⟩) (fullRoundsCost 3 4 _).count fun s => ?_
  refine CostIs.bind (K₂ := ⟨105812, 106747⟩) (partialRoundsCost 57 _).count fun s => ?_
  refine CostIs.bind (K₂ := ⟨19232, 19402⟩) (fullRoundsCost 72 3 _).count fun s => ?_
  refine CostIs.bind (K₂ := ⟨5192, 5236⟩) (boxCost _).count fun s => ?_
  refine CostIs.bind (K₂ := ⟨4938, 4981⟩) (unpackCost _).count fun a => ?_
  refine CostIs.bind (K₂ := ⟨4684, 4726⟩) (unpackCost _).count fun b => ?_
  refine CostIs.bind (K₂ := ⟨4430, 4471⟩) (unpackCost _).count fun c => ?_
  exact (columnCost _ _).count

end Solution.PoseidonBN254BLS12381.Baseline.Cost
