import Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface
import Solution.BabyJubJubScalarMulBLS12381.Correctness
import Solution.BabyJubJubScalarMulBLS12381.Structure
import Solution.BabyJubJubScalarMulBLS12381.Metadata
import Solution.BabyJubJubScalarMulBLS12381.WitnessSchedule

/-! The variable-base circuit: unpack the input point, multiply, return packed coordinates.
Each obligation is the library's statement about `scalarMul` plus the two unpacks. -/

namespace Solution.BabyJubJubScalarMulBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface
open Challenge.CostR1CS

def main (input : Var Input Host) : Circuit Host (Var Output Host) := do
  let x ← unpack input.x
  let y ← unpack input.y
  let R ← scalarMul input.k (x, y)
  return { x := R.1, y := R.2 }

/-- A canonical input coordinate represents its own residue. -/
private theorem inputAt (env : Environment Host) (x : Wire) (hx : (x.eval env).val < q) :
    ScalarAt env x ((x.eval env).val : Fq) := by
  unfold ScalarAt
  rw [ZMod.val_natCast_of_lt hx]

private theorem eval_output (env : Environment Host) (R : Wire × Wire) :
    eval env ({ x := R.1, y := R.2 } : Var Output Host) = { x := R.1.eval env, y := R.2.eval env } := by
  simp only [circuit_norm, explicit_provable_type]

theorem mainCost : circuitCost main ⟨6681470, 6741671⟩ := by
  intro input
  unfold main
  exact (inferInstance : Cost.HasCost _ ⟨6681470, 6741671⟩).count

open Shape in
private theorem main_checked {aff : Prop} (input : Var Input Host)
    (h : aff → Affine input.k ∧ Affine input.x ∧ Affine input.y) :
    Checked aff (main input) (fun out => Affine out.x ∧ Affine out.y) := by
  unfold main
  apply Checked.bind (unpack_checked _ fun ha => (h ha).2.1)
  intro X hX
  apply Checked.bind (unpack_checked _ fun ha => (h ha).2.2)
  intro Y hY
  apply Checked.bind (scalarMul_checked _ _ (fun ha => (h ha).1) fun ha => ⟨hX ha, hY ha⟩)
  intro R hR
  exact Checked.pure _ hR

theorem mainIR : Challenge.WitgenIR.witgenIsIR main :=
  fun input => (main_checked (aff := False) input False.elim).ir

theorem mainR1CS : isR1CS main := by
  intro input hv
  have hk : Affine input.k := hv 0 (by decide)
  have hx : Affine input.x := hv 1 (by decide)
  have hy : Affine input.y := hv 2 (by decide)
  have h := main_checked (aff := True) input fun _ => ⟨hk, hx, hy⟩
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
  have part (f : Input Host → Host) (x : Wire)
      (hf : ∀ env : ProverEnvironment Host, f (eval env input) = x.eval env.toEnvironment) :
      Access.Reads n x := fun env env' he => by
    show x.eval env.toEnvironment = x.eval env'.toEnvironment
    rw [← hf, ← hf]
    exact congrArg f (hi env env' he)
  have hk := part (·.k) input.k fun env => by simp only [circuit_norm]
  have hx := part (·.x) input.x fun env => by simp only [circuit_norm]
  have hy := part (·.y) input.y fun env => by simp only [circuit_norm]
  have hs : Access.Safe n (main input) (fun _ _ => True) := by
    unfold main
    apply Access.Safe.bind (Access.unpackSafe hx)
    intro k1 h1 X hX
    apply Access.Safe.bind (Access.unpackSafe (Access.readsLater hy h1))
    intro k2 h2 Y hY
    apply Access.Safe.bind (Access.scalarMulSafe (Access.readsLater hk (h1.trans h2))
      ⟨Access.wordLater hX h2, hY⟩)
    intro k3 h3 R _
    exact Access.Safe.pure _ fun _ _ => trivial
  exact (hs n le_rfl).1

private instance mainMeta (input : Var Input Host) : Metadata.Facts (main input) := by
  unfold main
  infer_instance

noncomputable instance elaborated : ElaboratedCircuit Host Input Output main where
  localLength _ := 6681470
  localLength_eq input n := by
    show ((main input).operations n).localLength = _
    rw [← Metadata.count_length, mainCost input n]
  subcircuitsConsistent input n := (mainMeta input).consistent n
  channelsLawful input n := (mainMeta input).lawful n

theorem requirementsChannelsLawful (input : Var Input Host) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  (mainMeta input).requirements n

theorem soundness : GeneralFormalCircuit.Soundness Host main Assumptions Spec := by
  rintro n env input_var input h_input ha holds
  obtain ⟨_, hx, hy, _⟩ := ha
  have hk' : input_var.k.eval env = input.k := by rw [← h_input]; simp only [circuit_norm]
  have hx' : input_var.x.eval env = input.x := by rw [← h_input]; simp only [circuit_norm]
  have hy' : input_var.y.eval env = input.y := by rw [← h_input]; simp only [circuit_norm]
  have hj : soundJudge env (main input_var) (fun out => Spec input (eval env out) env.data) := by
    unfold main
    apply soundJudge.bind (unpack_sound env _ _ (inputAt env input_var.x (hx' ▸ hx)))
    intro X hX
    apply soundJudge.bind (unpack_sound env _ _ (inputAt env input_var.y (hy' ▸ hy)))
    intro Y hY
    apply soundJudge.bind (scalarMul_sound env input_var.k (X, Y)
      (point (input_var.x.eval env) (input_var.y.eval env)) ⟨hX, hY⟩)
    intro R hR
    apply soundJudge.pure
    rw [eval_output]
    show (Expression.eval env R.1).val =
        (Specs.BabyJubJub.mul input.k.val (point input.x input.y)).x.val ∧
      (Expression.eval env R.2).val =
        (Specs.BabyJubJub.mul input.k.val (point input.x input.y)).y.val
    rw [← hk', ← hx', ← hy']
    exact hR
  exact hj n holds

theorem completeness :
    GeneralFormalCircuit.Completeness Host main ProverAssumptions ProverSpec := by
  rintro n env input_var hw input h_input ha
  obtain ⟨hk, hx, hy, _⟩ := ha
  have hk' : input_var.k.eval env.toEnvironment = input.k := by
    rw [← h_input]; simp only [circuit_norm]
  have hx' : input_var.x.eval env.toEnvironment = input.x := by
    rw [← h_input]; simp only [circuit_norm]
  have hy' : input_var.y.eval env.toEnvironment = input.y := by
    rw [← h_input]; simp only [circuit_norm]
  have hj : completeJudge env (main input_var) (fun _ => True) := by
    unfold main
    apply completeJudge.bind (unpack_complete env _ _
      (inputAt env.toEnvironment input_var.x (hx' ▸ hx)))
    intro X hX
    apply completeJudge.bind (unpack_complete env _ _
      (inputAt env.toEnvironment input_var.y (hy' ▸ hy)))
    intro Y hY
    apply completeJudge.bind (scalarMul_complete env input_var.k (X, Y)
      (point (input_var.x.eval env.toEnvironment) (input_var.y.eval env.toEnvironment))
      (hk' ▸ hk) ⟨hX, hY⟩)
    intro R _
    exact completeJudge.pure _ trivial
  exact ⟨(hj n hw).2, trivial⟩

end Solution.BabyJubJubScalarMulBLS12381.Baseline
