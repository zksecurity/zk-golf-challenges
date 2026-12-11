import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MainTheorems

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381

open Specs.BLS12381Fr
open Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface

def main : Var Input (F scalarPrime) → Circuit (F scalarPrime) (Var Output (F scalarPrime)) :=
  Baseline.main

noncomputable instance elaborated : ElaboratedCircuit (F scalarPrime) Input Output main :=
  Baseline.elaborated

@[reducible] def allocations : Nat := 6680962
@[reducible] def constraints : Nat := 6741161

theorem soundness : GeneralFormalCircuit.Soundness (F scalarPrime) main Assumptions Spec :=
  Baseline.soundness

theorem completeness :
    GeneralFormalCircuit.Completeness (F scalarPrime) main ProverAssumptions ProverSpec :=
  Baseline.completeness

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  Baseline.mainCost

theorem isR1CS : Challenge.CostR1CS.isR1CS main := Baseline.mainR1CS

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := Baseline.mainIR

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F scalarPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := Baseline.mainSafe

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] :=
  Baseline.requirementsChannelsLawful

end Solution.BabyJubJubScalarMulFixedBaseBLS12381
