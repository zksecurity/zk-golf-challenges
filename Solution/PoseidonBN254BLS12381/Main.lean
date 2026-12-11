import Solution.PoseidonBN254BLS12381.MainTheorems
import Solution.PoseidonBN254BLS12381.Structure
import Solution.PoseidonBN254BLS12381.WitnessSchedule

namespace Solution.PoseidonBN254BLS12381

open Specs.BLS12381Fr
open Challenge.Instances.PoseidonBN254BLS12381.Interface

def main : Var Input (F scalarPrime) → Circuit (F scalarPrime) (Var Output (F scalarPrime)) :=
  Baseline.main

noncomputable instance elaborated : ElaboratedCircuit (F scalarPrime) Input Output main :=
  Baseline.Metadata.elaborated

@[reducible] def allocations : Nat := 1304336
@[reducible] def constraints : Nat := 1315927

theorem soundness : GeneralFormalCircuit.Soundness (F scalarPrime) main Assumptions Spec :=
  Baseline.soundness

theorem completeness : GeneralFormalCircuit.Completeness (F scalarPrime) main ProverAssumptions ProverSpec :=
  Baseline.completeness

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  Baseline.Cost.mainCost

theorem isR1CS : Challenge.CostR1CS.isR1CS main := Baseline.Shape.mainR1CS

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := Baseline.Shape.mainIR

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F scalarPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := Baseline.Access.computableWitness

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  Baseline.Metadata.requirementsChannelsLawful

end Solution.PoseidonBN254BLS12381
