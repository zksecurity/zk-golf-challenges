import Solution.BabyJubJubScalarMulGF2.Soundness
import Solution.BabyJubJubScalarMulGF2.CostProof

namespace Solution.BabyJubJubScalarMulGF2

open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Challenge.CostR1CS

attribute [local irreducible] Builder.layout

/-- The variable-base circuit: one rank-one row per AND of the double-and-add ladder. -/
@[noinline] def main : Var Input (F p2) → Circuit (F p2) (Var Output (F p2)) := fun input =>
  let plan := Builder.layout 762
  Netlist.circuit plan.2.toList (outputs plan) input

-- Compiling this closed instance as a native constant would build the gate list when the
-- module is loaded. Every netlist term below names `F p2`, never its abbreviation `K`: the
-- kernel would otherwise unfold both sides to compare them and evaluate the netlist.
noncomputable instance elaborated : ElaboratedCircuit (F p2) Input Output main :=
  Netlist.elaborated (K := F p2) (Builder.layout 762).2.toList (outputs (Builder.layout 762))

theorem soundness : GeneralFormalCircuit.Soundness (F p2) main Assumptions Spec :=
  circuitSoundness

theorem completeness :
    GeneralFormalCircuit.Completeness (F p2) main ProverAssumptions ProverSpec :=
  Netlist.complete (K := F p2) _ _ ProverAssumptions ProverSpec fun _ _ _ => trivial

@[reducible] def allocations : Nat := 696698188
@[reducible] def constraints : Nat := 696698188

/-- Each AND accounts for exactly one allocation and one R1CS constraint. -/
theorem mainCost : circuitCost main ⟨allocations, constraints⟩ := by
  intro input n
  have h := Netlist.cost (K := F p2) (Input := Input) (Builder.layout 762).2.toList
    (outputs (Builder.layout 762)) input n
  rw [Array.length_toList, Builder.count_layout, Builder.layoutCount_eq] at h
  exact h

theorem isR1CS : Challenge.CostR1CS.isR1CS main :=
  Netlist.r1cs (K := F p2) (Builder.layout 762).2.toList (outputs (Builder.layout 762))

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main :=
  Netlist.ir (K := F p2) (Builder.layout 762).2.toList (outputs (Builder.layout 762))

theorem computableWitness (n : Nat) (input : Var Input (F p2))
    (h : ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F p2) => eval env input)) :
    (main input).ComputableWitnesses n :=
  Netlist.computable (K := F p2) (Builder.layout 762).2.toList (outputs (Builder.layout 762)) n
    input h

theorem requirementsChannelsLawful (input : Var Input (F p2)) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  Netlist.channels (K := F p2) (Builder.layout 762).2.toList (outputs (Builder.layout 762))
    input n

end Solution.BabyJubJubScalarMulGF2
