import Solution.PoseidonBN254GF2.HashRefinement
import Solution.PoseidonBN254GF2.Soundness
import Solution.PoseidonBN254GF2.CostProof
import Solution.PoseidonBN254GF2.Netlist

namespace Solution.PoseidonBN254GF2

open Challenge.F2Bits Challenge.Instances.PoseidonBN254GF2.Interface
open Challenge.CostR1CS

attribute [local irreducible] Builder.layout


/-- The full circuit for the binary instance. -/
@[noinline] def main : Var Input (F p2) → Circuit (F p2) (Var Output (F p2)) := fun input =>
  let plan := Builder.layout 508
  Netlist.circuit plan.2.toList plan.1 input

-- Elaboration metadata is used by proofs. Compiling this closed instance as a
-- native constant would materialize the full gate list when the module is loaded.
noncomputable instance elaborated : ElaboratedCircuit (F p2) Input Output main :=
  Netlist.elaborated (Builder.layout 508).2.toList (Builder.layout 508).1

theorem soundness : GeneralFormalCircuit.Soundness (F p2) main Assumptions Spec :=
  circuitSoundness Builder.hashRule

theorem completeness : GeneralFormalCircuit.Completeness (F p2) main ProverAssumptions ProverSpec :=
  Netlist.complete (Builder.layout 508).2.toList (Builder.layout 508).1

/-- Each AND accounts for exactly one allocation and one R1CS constraint. -/
theorem gateCost : circuitCost main ⟨(Builder.layout 508).2.size, (Builder.layout 508).2.size⟩ := by
  intro input n
  have h := Netlist.cost (Builder.layout 508).2.toList (Builder.layout 508).1 input n
  simp only [Array.length_toList] at h
  exact h

@[reducible] def allocations : Nat := 112513350
@[reducible] def constraints : Nat := 112513350

theorem mainCost : circuitCost main ⟨allocations, constraints⟩ := by
  have h := gateCost
  rw [Builder.count_layout, Builder.hashCount_eq] at h
  exact h

theorem isR1CS : Challenge.CostR1CS.isR1CS main := Netlist.r1cs (Builder.layout 508).2.toList (Builder.layout 508).1
theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := Netlist.ir (Builder.layout 508).2.toList (Builder.layout 508).1

theorem computableWitness (n : Nat) (input : Var Input (F p2))
    (h : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F p2) => eval env input)) :
    (main input).ComputableWitnesses n := Netlist.computable (Builder.layout 508).2.toList (Builder.layout 508).1 n input h

theorem requirementsChannelsLawful (input : Var Input (F p2)) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  Netlist.channels (Builder.layout 508).2.toList (Builder.layout 508).1 input n

end Solution.PoseidonBN254GF2
