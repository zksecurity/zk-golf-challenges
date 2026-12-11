import Solution.PoseidonBN254BLS12381.Count

namespace Solution.PoseidonBN254BLS12381.Baseline.Metadata

open Challenge.CostR1CS
open Challenge.Instances.PoseidonBN254BLS12381.Interface

private class Metadata {α : Type} (c : Circuit Host α) : Prop where
  consistent n : (c.operations n).SubcircuitsConsistent n
  lawful n : (c.operations n).ChannelsLawful []
  requirements n : (c.operations n).RequirementsChannelsLawful [] []

private theorem requirements_append {a b : Operations Host}
    (ha : a.RequirementsChannelsLawful [] []) (hb : b.RequirementsChannelsLawful [] []) :
    (a ++ b).RequirementsChannelsLawful [] [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [Operations.subcircuitChannelsWithRequirements_append, List.mem_append] at hc
    exact hc.elim (fun h => ha.1 h) (fun h => hb.1 h)
  · intro c hc
    rw [Operations.shallowChannels_append, List.mem_append] at hc
    exact hc.elim (ha.2.1 c) (hb.2.1 c)
  · intro e he
    rw [Operations.InChannelsOrRequirements, Operations.forAllNoOffset_append]
    rw [ConstraintsHold.Shallow, Operations.forAllNoOffset_append] at he
    exact ⟨ha.2.2 _ he.1, hb.2.2 _ he.2⟩

private instance {α : Type} (x : α) : Metadata (pure x : Circuit Host α) where
  consistent _ := trivial
  lawful _ := Operations.channelsLawful_nil
  requirements _ := by simp only [circuit_norm, seval]

private instance bindMetadata {α β : Type} {c : Circuit Host α} {f : α → Circuit Host β}
    [hc : Metadata c] [hf : ∀ a, Metadata (f a)] : Metadata (c >>= f) where
  consistent n := by
    rw [Circuit.bind_operations_eq, Operations.SubcircuitsConsistent, Operations.forAll_append]
    exact ⟨hc.consistent n, by rw [Nat.add_comm]; exact (hf _).consistent _⟩
  lawful n := by
    rw [Circuit.bind_operations_eq]
    exact Operations.channelsLawful_append_of_channelsLawful (hc.lawful _) ((hf _).lawful _)
  requirements n := by
    rw [Circuit.bind_operations_eq]
    exact requirements_append (hc.requirements _) ((hf _).requirements _)

private theorem foldMetadata {α β : Type} (body : β → α → Circuit Host β) (xs : List α)
    (init : β) [∀ s i, Metadata (body s i)] : Metadata (xs.foldlM body init) := by
  induction xs generalizing init with
  | nil => change Metadata (pure init); infer_instance
  | cons x xs ih => change Metadata (body init x >>= _); infer_instance

private instance (x : Wire) : Metadata (Gadgets.toBits 254 (by decide) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

private instance (c : _) : Metadata (Circuit.witnessField (F := Host) c) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

private instance (x y : Wire) : Metadata (x === y) := by
  change Metadata (Expression.assertEquals x y)
  unfold Expression.assertEquals
  constructor <;> intro n <;> simp only [circuit_norm, seval]

private instance (x : Var (Solution.PoseidonBN254BLS12381.MulMod.Inputs 4) Host) :
    Metadata (subcircuit (Solution.PoseidonBN254BLS12381.MulMod.circuit params) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

private instance unpackMeta (x : Wire) : Metadata (unpack x) := by unfold unpack; infer_instance
private instance (x y : Wire) : Metadata (add x y) := by unfold add; infer_instance
private instance (x y : Word) : Metadata (mulWords x y) := by unfold mulWords; infer_instance

private theorem proj_unpack : arithmetic.unpack = unpack := rfl
private theorem proj_add : arithmetic.add = add := rfl

private instance (x : Wire) : Metadata (Schedule.fifth arithmetic x) := by
  unfold Schedule.fifth arithmetic
  infer_instance

private instance columnMeta (s : Vector Word 3) (i : Fin 3) : Metadata (Schedule.mixColumn arithmetic s i) := by
  unfold Schedule.mixColumn arithmetic
  infer_instance

private instance (s : Schedule.State Wire) : Metadata (Schedule.mix arithmetic s) := by
  unfold Schedule.mix
  simp only [proj_unpack]
  infer_instance

private instance arkMeta (o : Nat) (s : Schedule.State Wire) : Metadata (Schedule.ark arithmetic o s) := by
  unfold Schedule.ark arithmetic
  infer_instance

private instance boxMeta (s : Schedule.State Wire) : Metadata (Schedule.fullSbox arithmetic s) := by
  unfold Schedule.fullSbox
  infer_instance

private instance (o : Nat) (s : Schedule.State Wire) : Metadata (Schedule.fullRound arithmetic o s) := by
  unfold Schedule.fullRound
  infer_instance

private instance (o : Nat) (s : Schedule.State Wire) : Metadata (Schedule.partialRound arithmetic o s) := by
  unfold Schedule.partialRound
  simp only [proj_add]
  infer_instance

private instance fullRounds (start n : Nat) (s : Schedule.State Wire) :
    Metadata ((List.range n).foldlM (fun s i => Schedule.fullRound arithmetic (start + 3*i) s) s) :=
  foldMetadata _ _ _

private instance partialRounds (n : Nat) (s : Schedule.State Wire) :
    Metadata ((List.range n).foldlM (fun s i => Schedule.partialRound arithmetic (15 + i) s) s) :=
  foldMetadata _ _ _

private instance (input : Var Input Host) : Metadata (main input) := by
  unfold main Schedule.run
  refine @bindMetadata _ _ _ _ (arkMeta _ _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (fullRounds 3 4 _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (partialRounds 57 _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (fullRounds 72 3 _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (boxMeta _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (unpackMeta _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (unpackMeta _) fun _ => ?_
  refine @bindMetadata _ _ _ _ (unpackMeta _) fun _ => ?_
  exact columnMeta _ _

mutual
  private theorem nested_length (s : NestedOperations Host) :
      (nestedCount s).allocations = FlatOperation.localLength s.toFlat := by
    cases s with
    | single op => cases op <;> simp [nestedCount, NestedOperations.toFlat, flatOperationCount, Count.zero, FlatOperation.localLength]
    | nested bundle =>
      obtain ⟨_, ops⟩ := bundle
      simpa only [nestedCount, NestedOperations.toFlat] using nested_list_length ops
  private theorem nested_list_length (ops : List (NestedOperations Host)) :
      (nestedListCount ops).allocations = FlatOperation.localLength (ops.flatMap NestedOperations.toFlat) := by
    cases ops with
    | nil => rfl
    | cons x xs =>
      change (nestedCount x).allocations + (nestedListCount xs).allocations = _
      rw [List.flatMap_cons, FlatOperation.localLength_append, nested_length, nested_list_length]
end

private theorem count_length (ops : Operations Host) :
    (operationCount ops).allocations = ops.localLength := by
  induction ops using Operations.induct with
  | empty => rfl
  | witness _ _ _ ih => exact congrArg (_ + ·) ih
  | assert _ _ ih | lookup _ _ ih | interact _ _ ih =>
    change 0 + _ = _
    rw [Nat.zero_add]
    exact ih
  | subcircuit s _ ih =>
    change (nestedCount s.ops).allocations + _ = s.localLength + _
    rw [nested_length, ← s.localLength_eq, ih]

noncomputable instance elaborated : ElaboratedCircuit Host Input Output main where
  localLength _ := 1304336
  localLength_eq input n := by
    show ((main input).operations n).localLength = _
    rw [← count_length, Cost.mainCost input n]
  subcircuitsConsistent input n := (inferInstance : Metadata (main input)).consistent n
  channelsLawful input n := (inferInstance : Metadata (main input)).lawful n

theorem requirementsChannelsLawful (input : Var Input Host) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  (inferInstance : Metadata (main input)).requirements n

end Solution.PoseidonBN254BLS12381.Baseline.Metadata
