import Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
import Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Cost
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
The zkGolf comparator checks a submission's declarations against these types.
The proof holes belong to the organizer's statement template.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2

open Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Challenge.F2Bits

def main : Var Input (F p2) → Circuit (F p2) (Var Output (F p2)) := sorry

instance elaborated : ElaboratedCircuit (F p2) Input Output main := sorry

theorem soundness : GeneralFormalCircuit.Soundness (F p2) main Assumptions Spec := sorry

theorem completeness :
    GeneralFormalCircuit.Completeness (F p2) main ProverAssumptions ProverSpec := sorry

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ := sorry

theorem isR1CS : Challenge.CostR1CS.isR1CS main := sorry

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := sorry

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F p2) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := sorry

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] := sorry

def formalCircuit : GeneralFormalCircuit (F p2) Input Output where
  main := main
  elaborated := elaborated
  requirementsChannelsLawful := requirementsChannelsLawful
  Assumptions := Assumptions
  Spec := Spec
  ProverAssumptions := ProverAssumptions
  ProverSpec := ProverSpec
  soundness := soundness
  completeness := completeness

end Solution.BabyJubJubScalarMulFixedBaseGF2
