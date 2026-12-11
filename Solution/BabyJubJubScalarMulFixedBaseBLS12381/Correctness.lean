import Solution.BabyJubJubScalarMulFixedBaseBLS12381.DivLeaves
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.ScheduleModel

/-! The schedule instantiated twice, once per judge, gives soundness and completeness of
`scalarMul` against the trusted `mul`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq Point)

@[reducible] private def soundModel (env : Environment Host) : Schedule.Model arithmetic where
  judge := soundJudge env
  pureRule := fun h => soundJudge.pure _ h
  bindRule := soundJudge.bind
  bit := BitAt env
  wire := ScalarAt env
  limbs := LimbsAt env
  constRule := scalarConst env
  constLimbsRule := constLimbs env
  packRule := pack_rep env _ _
  addRule := add_sound env _ _ _ _
  subRule := sub_sound env _ _ _ _
  mulRule := mul_sound env _ _ _ _
  divRule := div_sound env _ _ _ _
  selectRule := select_sound env _ _ _ _ _ _

@[reducible] private def completeModel (env : ProverEnvironment Host) : Schedule.Model arithmetic where
  judge := completeJudge env
  pureRule := fun h => completeJudge.pure _ h
  bindRule := completeJudge.bind
  bit := BitAt env.toEnvironment
  wire := ScalarAt env.toEnvironment
  limbs := LimbsAt env.toEnvironment
  constRule := scalarConst env.toEnvironment
  constLimbsRule := constLimbs env.toEnvironment
  packRule := pack_rep env.toEnvironment _ _
  addRule := add_complete env _ _ _ _
  subRule := sub_complete env _ _ _ _
  mulRule := mul_complete env _ _ _ _
  divRule := div_complete env _ _ _ _
  selectRule := select_complete env _ _ _ _ _ _

theorem toBits_sound (env : Environment Host) (k : Wire) :
    soundJudge env (Gadgets.toBits 254 (by decide) k) (fun bits => (k.eval env).val < 2 ^ 254 ∧
      bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 (k.eval env)) := by
  intro n h
  simp only [circuit_norm, Gadgets.toBits] at h ⊢
  exact h

theorem toBits_complete (env : ProverEnvironment Host) (k : Wire)
    (hk : (k.eval env.toEnvironment).val < 2 ^ 254) :
    completeJudge env (Gadgets.toBits 254 (by decide) k) (fun bits =>
      bits.map (Expression.eval env.toEnvironment) =
        Utils.Bits.fieldToBits 254 (k.eval env.toEnvironment)) := by
  intro n h
  simp only [circuit_norm, Gadgets.toBits] at h ⊢
  exact ⟨(h hk).2, hk⟩

/-- The bit wires, most significant first, represent the scalar's bits. -/
theorem bits_rep (env : Environment Host) (k : Host) (bits : Vector Wire 254)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 k) :
    List.Forall₂ (BitAt env) bits.toList.reverse
      ((List.range Specs.BabyJubJub.scalarBits).reverse.map k.val.testBit) := by
  rw [List.map_reverse, List.forall₂_reverse_iff, List.forall₂_iff_get]
  refine ⟨by simp, fun i h₁ h₂ => ?_⟩
  have hi : i < 254 := by simpa using h₁
  simp only [List.get_eq_getElem, Vector.getElem_toList, List.getElem_map, List.getElem_range]
  have h := congrArg (fun v : Vector Host 254 => v[i]) hb
  simp only [Vector.getElem_map, Utils.Bits.getElem_fieldToBits, Nat.shiftRight_eq_div_pow] at h
  unfold BitAt
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (k.val / 2 ^ i) with h2 | h2 <;> simp [h2]

theorem scalarMul_sound (env : Environment Host) (k : Wire) (P : Word × Word) (u : Point)
    (hP : LimbsAt env P.1 u.x ∧ LimbsAt env P.2 u.y) :
    soundJudge env (scalarMul k P) (fun R =>
      ScalarAt env R.1 (Specs.BabyJubJub.mul (k.eval env).val u).x ∧
        ScalarAt env R.2 (Specs.BabyJubJub.mul (k.eval env).val u).y) := by
  unfold scalarMul
  apply soundJudge.bind (toBits_sound env k)
  intro bits hbits
  have hr : soundJudge env (Schedule.run arithmetic bits.toList.reverse P) (fun R =>
      LimbsAt env R.1 (Schedule.coords (Specs.BabyJubJub.mul (k.eval env).val u)).1 ∧
        LimbsAt env R.2 (Schedule.coords (Specs.BabyJubJub.mul (k.eval env).val u)).2) := by
    rw [← Schedule.run_eq_mul]
    exact (soundModel env).runRule (u := Schedule.coords u) hP (bits_rep env _ bits hbits.2)
  apply soundJudge.bind hr
  intro R hR
  apply soundJudge.pure
  exact ⟨pack_rep env _ _ hR.1, pack_rep env _ _ hR.2⟩

theorem scalarMul_complete (env : ProverEnvironment Host) (k : Wire) (P : Word × Word) (u : Point)
    (hk : (k.eval env.toEnvironment).val < 2 ^ 254)
    (hP : LimbsAt env.toEnvironment P.1 u.x ∧ LimbsAt env.toEnvironment P.2 u.y) :
    completeJudge env (scalarMul k P) (fun R =>
      ScalarAt env.toEnvironment R.1 (Specs.BabyJubJub.mul (k.eval env.toEnvironment).val u).x ∧
        ScalarAt env.toEnvironment R.2
          (Specs.BabyJubJub.mul (k.eval env.toEnvironment).val u).y) := by
  unfold scalarMul
  apply completeJudge.bind (toBits_complete env k hk)
  intro bits hbits
  have hr : completeJudge env (Schedule.run arithmetic bits.toList.reverse P) (fun R =>
      LimbsAt env.toEnvironment R.1
          (Schedule.coords (Specs.BabyJubJub.mul (k.eval env.toEnvironment).val u)).1 ∧
        LimbsAt env.toEnvironment R.2
          (Schedule.coords (Specs.BabyJubJub.mul (k.eval env.toEnvironment).val u)).2) := by
    rw [← Schedule.run_eq_mul]
    exact (completeModel env).runRule (u := Schedule.coords u) hP
      (bits_rep env.toEnvironment _ bits hbits)
  apply completeJudge.bind hr
  intro R hR
  apply completeJudge.pure
  exact ⟨pack_rep env.toEnvironment _ _ hR.1, pack_rep env.toEnvironment _ _ hR.2⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
