import Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface
import Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Cost
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-! Solver obligations for the BLS12-381 scalar-field circuit. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381

open Specs.BLS12381Fr
open Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface

def main : Var Input (F scalarPrime) → Circuit (F scalarPrime) (Var Output (F scalarPrime)) := sorry

instance elaborated : ElaboratedCircuit (F scalarPrime) Input Output main := sorry

theorem soundness : GeneralFormalCircuit.Soundness (F scalarPrime) main Assumptions Spec := sorry
theorem completeness : GeneralFormalCircuit.Completeness (F scalarPrime) main ProverAssumptions ProverSpec := sorry

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ := sorry
theorem isR1CS : Challenge.CostR1CS.isR1CS main := sorry
theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := sorry

theorem computableWitness : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F scalarPrime) => eval env input) →
  Circuit.ComputableWitnesses (main input) n := sorry

theorem requirementsChannelsLawful : ∀ input offset,
  ((main input).operations offset).RequirementsChannelsLawful
    elaborated.channelsWithGuarantees [] := sorry

def formalCircuit : GeneralFormalCircuit (F scalarPrime) Input Output :=
  {
    main := main
    requirementsChannelsLawful := requirementsChannelsLawful
    Assumptions := Assumptions
    Spec := Spec
    ProverAssumptions := ProverAssumptions
    ProverSpec := ProverSpec
    soundness := soundness
    completeness := completeness
  }

end Solution.BabyJubJubScalarMulFixedBaseBLS12381
