import Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Correctness
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Structure
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Metadata
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitnessSchedule

/-! The fixed-base circuit: the variable-base schedule with `base8` as constant limbs. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq base8)
open Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface
open Challenge.CostR1CS

/-- `base8` as constant limbs. -/
def basePoint : Word × Word :=
  (arithmetic.constLimbs base8.x.val, arithmetic.constLimbs base8.y.val)

def main (input : Var Input Host) : Circuit Host (Var Output Host) := do
  let R ← scalarMul input.k basePoint
  return { x := R.1, y := R.2 }

private theorem base_rep (env : Environment Host) :
    LimbsAt env basePoint.1 base8.x ∧ LimbsAt env basePoint.2 base8.y := by
  have hx := constLimbs env base8.x.val
  have hy := constLimbs env base8.y.val
  rw [ZMod.natCast_zmod_val] at hx hy
  exact ⟨hx, hy⟩

private theorem eval_output (env : Environment Host) (R : Wire × Wire) :
    eval env ({ x := R.1, y := R.2 } : Var Output Host) = { x := R.1.eval env, y := R.2.eval env } := by
  simp only [circuit_norm, explicit_provable_type]

theorem mainCost : circuitCost main ⟨6680962, 6741161⟩ := by
  intro input
  unfold main
  exact (inferInstance : Cost.HasCost _ ⟨6680962, 6741161⟩).count

open Shape in
private theorem main_checked {aff : Prop} (input : Var Input Host) (h : aff → Affine input.k) :
    Checked aff (main input) (fun out => Affine out.x ∧ Affine out.y) := by
  unfold main
  apply Checked.bind (scalarMul_checked _ _ h fun _ => ⟨constWord_affine _, constWord_affine _⟩)
  intro R hR
  exact Checked.pure _ hR

theorem mainIR : Challenge.WitgenIR.witgenIsIR main :=
  fun input => (main_checked (aff := False) input False.elim).ir

theorem mainR1CS : isR1CS main := by
  intro input hv
  have hk : Affine input.k := hv 0 (by decide)
  have h := main_checked (aff := True) input fun _ => hk
  refine ⟨h.rank trivial, ?_⟩
  intro n i hi
  have hi' : i < 2 := hi
  have ho := h.output n trivial
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ho.1
  · exact ho.2

theorem mainSafe (n : Nat) (input : Var Input Host)
    (hi : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Host => eval env input)) :
    Circuit.ComputableWitnesses (main input) n := by
  have hk : Access.Reads n input.k := fun env env' he => by
    show input.k.eval env.toEnvironment = input.k.eval env'.toEnvironment
    have h := congrArg (·.k) (hi env env' he)
    simpa only [circuit_norm] using h
  have hs : Access.Safe n (main input) (fun _ _ => True) := by
    unfold main
    apply Access.Safe.bind (Access.scalarMulSafe hk
      ⟨Access.constLimbsRead _ _, Access.constLimbsRead _ _⟩)
    intro k _ R _
    exact Access.Safe.pure _ fun _ _ => trivial
  exact (hs n le_rfl).1

private instance mainMeta (input : Var Input Host) : Metadata.Facts (main input) := by
  unfold main
  infer_instance

noncomputable instance elaborated : ElaboratedCircuit Host Input Output main where
  localLength _ := 6680962
  localLength_eq input n := by
    show ((main input).operations n).localLength = _
    rw [← Metadata.count_length, mainCost input n]
  subcircuitsConsistent input n := (mainMeta input).consistent n
  channelsLawful input n := (mainMeta input).lawful n

theorem requirementsChannelsLawful (input : Var Input Host) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  (mainMeta input).requirements n

theorem soundness : GeneralFormalCircuit.Soundness Host main Assumptions Spec := by
  rintro n env input_var input h_input _ holds
  have hk' : input_var.k.eval env = input.k := by rw [← h_input]; simp only [circuit_norm]
  have hj : soundJudge env (main input_var) (fun out => Spec input (eval env out) env.data) := by
    unfold main
    apply soundJudge.bind (scalarMul_sound env input_var.k basePoint base8 (base_rep env))
    intro R hR
    apply soundJudge.pure
    rw [eval_output]
    show (Expression.eval env R.1).val = (Specs.BabyJubJub.mul input.k.val base8).x.val ∧
      (Expression.eval env R.2).val = (Specs.BabyJubJub.mul input.k.val base8).y.val
    rw [← hk']
    exact hR
  exact hj n holds

theorem completeness :
    GeneralFormalCircuit.Completeness Host main ProverAssumptions ProverSpec := by
  rintro n env input_var hw input h_input hk
  have hk' : input_var.k.eval env.toEnvironment = input.k := by
    rw [← h_input]; simp only [circuit_norm]
  have hj : completeJudge env (main input_var) (fun _ => True) := by
    unfold main
    apply completeJudge.bind (scalarMul_complete env input_var.k basePoint base8
      (hk' ▸ hk) (base_rep env.toEnvironment))
    intro R _
    exact completeJudge.pure _ trivial
  exact ⟨(hj n hw).2, trivial⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
