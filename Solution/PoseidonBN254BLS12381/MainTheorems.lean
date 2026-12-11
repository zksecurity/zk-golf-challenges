import Solution.PoseidonBN254BLS12381.Leaves
import Solution.PoseidonBN254BLS12381.ScheduleModel
import Solution.PoseidonBN254BLS12381.Metadata

namespace Solution.PoseidonBN254BLS12381.Baseline

open Challenge.Instances.PoseidonBN254BLS12381.Interface

private def soundModel (env : Environment Host) : Schedule.Model arithmetic where
  judge := soundJudge env
  wire := ScalarAt env
  limbs := LimbsAt env
  pureRule := fun h => soundJudge.pure _ h
  bindRule := soundJudge.bind
  weaken := soundJudge.weaken
  constRule := scalarConst env
  constLimbsRule := constLimbs env
  unpackRule := unpack_sound env _ _
  addRule := add_sound env _ _ _ _
  mulRule := mulWords_sound env _ _ _ _

private def completeModel (env : ProverEnvironment Host) : Schedule.Model arithmetic where
  judge := completeJudge env
  wire := ScalarAt env.toEnvironment
  limbs := LimbsAt env.toEnvironment
  pureRule := fun h => completeJudge.pure _ h
  bindRule := completeJudge.bind
  weaken := completeJudge.weaken
  constRule := scalarConst env.toEnvironment
  constLimbsRule := constLimbs env.toEnvironment
  unpackRule := unpack_complete env _ _
  addRule := add_complete env _ _ _ _
  mulRule := mulWords_complete env _ _ _ _

private theorem inputAt (env : Environment Host) (x : Wire)
    (hx : (x.eval env).val < ZkGolfPoseidon.modulus) :
    ScalarAt env x ((x.eval env).val : Fr) := by
  unfold ScalarAt
  rw [ZMod.val_natCast_of_lt hx]

theorem soundness : GeneralFormalCircuit.Soundness Host main Assumptions Spec := by
  rintro n env xs _ rfl ha holds
  obtain ⟨hx, hy⟩ := ha
  simp only [circuit_norm] at hx hy
  have hr := (soundModel env).runRule (inputAt env xs.1 hx) (inputAt env xs.2 hy) n holds
  refine ⟨?_, hr.2⟩
  have hout : (((main xs).output n).eval env).val =
      ZkGolfPoseidon.hash (xs.1.eval env).val (xs.2.eval env).val := hr.1
  simpa only [Spec, circuit_norm] using hout

theorem completeness : GeneralFormalCircuit.Completeness Host main ProverAssumptions ProverSpec := by
  rintro n env xs hw _ rfl ha
  obtain ⟨hx, hy⟩ := ha
  simp only [circuit_norm] at hx hy
  have hr := (completeModel env).runRule (inputAt env.toEnvironment xs.1 hx)
    (inputAt env.toEnvironment xs.2 hy) n hw
  exact ⟨hr.2, trivial⟩

end Solution.PoseidonBN254BLS12381.Baseline
