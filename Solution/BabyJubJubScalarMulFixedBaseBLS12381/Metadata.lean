import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Count

/-! Subcircuit consistency and channel lawfulness, closed under bind and folds, and the
allocation count read back as the local length. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Metadata

open Challenge.CostR1CS

class Facts {α : Type} (c : Circuit Host α) : Prop where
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

instance {α : Type} (x : α) : Facts (pure x : Circuit Host α) where
  consistent _ := trivial
  lawful _ := Operations.channelsLawful_nil
  requirements _ := by simp only [circuit_norm, seval]

instance bindMetadata {α β : Type} {c : Circuit Host α} {f : α → Circuit Host β}
    [hc : Facts c] [hf : ∀ a, Facts (f a)] : Facts (c >>= f) where
  consistent n := by
    rw [Circuit.bind_operations_eq, Operations.SubcircuitsConsistent, Operations.forAll_append]
    exact ⟨hc.consistent n, by rw [Nat.add_comm]; exact (hf _).consistent _⟩
  lawful n := by
    rw [Circuit.bind_operations_eq]
    exact Operations.channelsLawful_append_of_channelsLawful (hc.lawful _) ((hf _).lawful _)
  requirements n := by
    rw [Circuit.bind_operations_eq]
    exact requirements_append (hc.requirements _) ((hf _).requirements _)

theorem foldMetadata {α β : Type} (body : β → α → Circuit Host β) (xs : List α)
    (init : β) (h : ∀ s i, Facts (body s i)) : Facts (xs.foldlM body init) := by
  induction xs generalizing init with
  | nil => change Facts (pure init); infer_instance
  | cons x xs ih =>
    change Facts (body init x >>= _)
    exact @bindMetadata _ _ _ _ (h _ _) ih

instance (x : Wire) : Facts (Gadgets.toBits 254 (by decide) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

instance (c : _) : Facts (Circuit.witnessField (F := Host) c) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance (ir : Witgen.WitgenIR Host 4) : Facts (witnessIR (fields 4) ir) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance (x y : Wire) : Facts (x === y) := by
  change Facts (Expression.assertEquals x y)
  unfold Expression.assertEquals
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance (x : Word) : Facts (assertion (Normalize.circuit params) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

instance (x : Var (LessThan.Inputs 4) Host) : Facts (assertion (LessThan.circuit params) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

instance unpackMeta (x : Wire) : Facts (unpack x) := by unfold unpack; infer_instance
instance (x y : Wire) : Facts (add x y) := by unfold add; infer_instance
instance (x y : Wire) : Facts (sub x y) := by unfold sub; infer_instance
instance (x y : Word) : Facts (mul x y) := by
  constructor <;> intro n <;> simp only [mul, circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]
instance (b s t : Wire) : Facts (muxLimb b s t) := by unfold muxLimb; infer_instance
instance (b : Wire) (s t : Word) : Facts (select b s t) := by unfold select; infer_instance
instance (x : Wire) : Facts (isZero x) := by unfold isZero; infer_instance
instance (prog : Witgen.M Host (Witgen.VExpr Host 4)) : Facts (witnessVectorProgram 4 prog) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance (a b : Word) : Facts (MulMod.witnessedMul a b) := by
  constructor <;> intro n <;> simp +arith only [MulMod.witnessedMul, circuit_norm, seval]

instance (x : Var (EqViaCarries.Inputs 4) Host) :
    Facts (assertion (EqViaCarries.circuit params) x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

instance (a b r : Word) : Facts (productCheck a b r) := by unfold productCheck; infer_instance

set_option synthInstance.maxSize 512 in
instance (x y : Wire) : Facts (div x y) := by unfold div; infer_instance

private theorem proj_add : arithmetic.add = add := rfl
private theorem proj_sub : arithmetic.sub = sub := rfl
private theorem proj_mul : arithmetic.mul = mul := rfl
private theorem proj_div : arithmetic.div = div := rfl
private theorem proj_select : arithmetic.select = select := rfl

set_option synthInstance.maxSize 512 in
instance (P Q : Word × Word) : Facts (Schedule.edwardsAdd arithmetic P Q) := by
  unfold Schedule.edwardsAdd
  simp only [proj_add, proj_sub, proj_mul, proj_div]
  infer_instance

set_option synthInstance.maxSize 512 in
instance (P : Word × Word) : Facts (Schedule.edwardsDouble arithmetic P) := by
  unfold Schedule.edwardsDouble
  simp only [proj_add, proj_sub, proj_mul, proj_div]
  infer_instance

instance stepMeta (P acc : Word × Word) (b : Wire) : Facts (Schedule.step arithmetic P acc b) := by
  unfold Schedule.step
  simp only [proj_select]
  infer_instance

instance (bits : List Wire) (P : Word × Word) : Facts (Schedule.run arithmetic bits P) :=
  foldMetadata _ _ _ fun _ _ => stepMeta _ _ _

instance scalarMulMeta (k : Wire) (P : Word × Word) : Facts (scalarMul k P) := by
  unfold scalarMul
  infer_instance

mutual
  private theorem nested_length (s : NestedOperations Host) :
      (nestedCount s).allocations = FlatOperation.localLength s.toFlat := by
    cases s with
    | single op => cases op <;> simp [nestedCount, NestedOperations.toFlat, flatOperationCount,
        Count.zero, FlatOperation.localLength]
    | nested bundle =>
      obtain ⟨_, ops⟩ := bundle
      simpa only [nestedCount, NestedOperations.toFlat] using nested_list_length ops
  private theorem nested_list_length (ops : List (NestedOperations Host)) :
      (nestedListCount ops).allocations =
        FlatOperation.localLength (ops.flatMap NestedOperations.toFlat) := by
    cases ops with
    | nil => rfl
    | cons x xs =>
      change (nestedCount x).allocations + (nestedListCount xs).allocations = _
      rw [List.flatMap_cons, FlatOperation.localLength_append, nested_length, nested_list_length]
end

/-- Every allocation is a witness cell, so the count is the local length. -/
theorem count_length (ops : Operations Host) :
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

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Metadata
