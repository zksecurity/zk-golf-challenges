import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Leaves

/-! Soundness and completeness of the product check `a · b ≡ r (mod q)`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)

theorem witnessProgram_sound (env : Environment Host) (prog : Witgen.M Host (Witgen.VExpr Host 4)) :
    soundJudge env (witnessVectorProgram 4 prog) (fun _ => True) := by
  intro n h
  simp only [circuit_norm] at h ⊢

theorem witnessedMul_sound (env : Environment Host) (a b : Word) :
    soundJudge env (MulMod.witnessedMul a b) (fun Pc =>
      Pc.map (Expression.eval env) = (bigIntMulNoReduce a b).map (Expression.eval env)) := by
  intro n h
  have hprod := MulMod.witnessedMul_soundness n a b env h
  refine ⟨?_, MulMod.witnessedMul_requirements n a b env⟩
  change Vector.map _ (MulMod.witnessedMul a b n).1 = _
  rw [MulMod.witnessedMul_output n a b]
  exact MulMod.witnessedMul_map_eval env n a b hprod

theorem witnessedMul_complete (env : ProverEnvironment Host) (a b : Word) :
    completeJudge env (MulMod.witnessedMul a b) (fun Pc =>
      Pc.map (Expression.eval env.toEnvironment) =
        (bigIntMulNoReduce a b).map (Expression.eval env.toEnvironment)) := by
  intro n h
  have hprod := MulMod.witnessedMul_usesLocalWitnesses n n a b env rfl h
  refine ⟨?_, MulMod.witnessedMul_completeness n a b env hprod⟩
  change Vector.map _ (MulMod.witnessedMul a b n).1 = _
  rw [MulMod.witnessedMul_output n a b]
  exact MulMod.witnessedMul_map_eval env.toEnvironment n a b fun t => (hprod t).symm

theorem eqViaCarries_sound (env : Environment Host) (lhs rhs : Vector Wire 7) :
    soundJudge env (assertion (EqViaCarries.circuit params) ⟨lhs, rhs⟩)
      (fun _ => (∀ k : Fin 7, (lhs[k.val].eval env).val < 5 * 2 ^ 128) →
        (∀ k : Fin 7, (rhs[k.val].eval env).val < 5 * 2 ^ 128) →
        polyValue 64 (lhs.map (Expression.eval env)) =
          polyValue 64 (rhs.map (Expression.eval env))) := by
  intro n h
  simp only [circuit_norm, EqViaCarries.circuit, EqViaCarries.Assumptions, EqViaCarries.Spec]
    at h ⊢
  simp only [eval_eqInputs, params_B, Vector.getElem_map] at h
  exact fun h1 h2 => h ⟨fun k => h1 k, fun k => h2 k⟩

theorem eqViaCarries_complete (env : ProverEnvironment Host) (lhs rhs : Vector Wire 7)
    (h1 : ∀ k : Fin 7, (lhs[k.val].eval env.toEnvironment).val < 5 * 2 ^ 128)
    (h2 : ∀ k : Fin 7, (rhs[k.val].eval env.toEnvironment).val < 5 * 2 ^ 128)
    (heq : polyValue 64 (lhs.map (Expression.eval env.toEnvironment)) =
      polyValue 64 (rhs.map (Expression.eval env.toEnvironment))) :
    completeJudge env (assertion (EqViaCarries.circuit params) ⟨lhs, rhs⟩) (fun _ => True) := by
  intro n _
  simp only [circuit_norm, EqViaCarries.circuit, EqViaCarries.Assumptions, EqViaCarries.Spec]
  simp only [eval_eqInputs, params_B, Vector.getElem_map]
  exact ⟨⟨fun k => h1 k, fun k => h2 k⟩, heq⟩

theorem polyValue_sumLow (env : Environment Host) (Sqn : Vector Wire 7) (r : Word)
    (hnw : ∀ k : Fin 4, (Sqn[k.val].eval env).val + (r[k.val].eval env).val < scalarPrime) :
    polyValue 64 ((sumLow Sqn r).map (Expression.eval env)) =
      polyValue 64 (Sqn.map (Expression.eval env)) + BigInt.value 64 (r.map (Expression.eval env)) := by
  rw [polyValue, polyValue, MulMod.value_map_eval]
  have hS : ∀ k : Fin 7, (((sumLow Sqn r).map (Expression.eval env))[k.val]).val =
      (Sqn[k.val].eval env).val + (if h : k.val < 4 then (r[k.val].eval env).val else 0) := by
    intro k
    rw [Vector.getElem_map]
    by_cases hk : k.val < 4
    · rw [dif_pos hk, sumLow_low Sqn r ⟨k.val, hk⟩]
      exact ZMod.val_add_of_lt (hnw ⟨k.val, hk⟩)
    · rw [dif_neg hk, sumLow_high Sqn r k.val k.isLt (by omega), Nat.add_zero]
  simp only [hS, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro k _
    rw [Vector.getElem_map]
  · have hz : ∑ x : Fin 3, (if h : 4 + x.val < 4 then (r[4 + x.val]'(by omega)).eval env |>.val
        else 0) * 2 ^ (64 * (4 + x.val)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [dif_neg (by omega), zero_mul]
    rw [show (7 : ℕ) = 4 + 3 from rfl, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.isLt]

private theorem limb_lt {env : Environment Host} {x : Word}
    (h : BigInt.Normalized 64 (x.map (Expression.eval env))) :
    ∀ i : Fin 4, (x[i.val].eval env).val < 2 ^ 64 := by
  intro i
  have := h i
  rwa [Fin.getElem_fin, Vector.getElem_map] at this

private theorem field_room : 4 * (2 ^ 64 * 2 ^ 64) < scalarPrime := by decide

/-- The carry check's coefficient bounds and the two integers it compares. -/
theorem check_values (env : Environment Host) (a b k r : Word) (Pc Sqn : Vector Wire 7)
    (ha : BigInt.Normalized 64 (a.map (Expression.eval env)))
    (hb : BigInt.Normalized 64 (b.map (Expression.eval env)))
    (hk : BigInt.Normalized 64 (k.map (Expression.eval env)))
    (hr : BigInt.Normalized 64 (r.map (Expression.eval env)))
    (hPc : Pc.map (Expression.eval env) = (bigIntMulNoReduce a b).map (Expression.eval env))
    (hSqn : Sqn.map (Expression.eval env) =
      (bigIntMulNoReduce k (constWord q)).map (Expression.eval env)) :
    (∀ i : Fin 7, (Pc[i.val].eval env).val < 5 * 2 ^ 128) ∧
    (∀ i : Fin 7, ((sumLow Sqn r)[i.val].eval env).val < 5 * 2 ^ 128) ∧
    polyValue 64 (Pc.map (Expression.eval env)) =
      BigInt.value 64 (a.map (Expression.eval env)) * BigInt.value 64 (b.map (Expression.eval env)) ∧
    polyValue 64 ((sumLow Sqn r).map (Expression.eval env)) =
      BigInt.value 64 (k.map (Expression.eval env)) * q + BigInt.value 64 (r.map (Expression.eval env)) := by
  have hn := qWord_valid env
  have hPc' : ∀ i : Fin 7, Pc[i.val].eval env = (bigIntMulNoReduce a b)[i.val].eval env := by
    intro i
    have := congrArg (fun v : Vector Host 7 => v[i.val]) hPc
    simpa only [Vector.getElem_map] using this
  have hSqn' : ∀ i : Fin 7, Sqn[i.val].eval env = (bigIntMulNoReduce k (constWord q))[i.val].eval env := by
    intro i
    have := congrArg (fun v : Vector Host 7 => v[i.val]) hSqn
    simpa only [Vector.getElem_map] using this
  have hPcb : ∀ i : Fin 7, (Pc[i.val].eval env).val < 4 * 2 ^ 128 := fun i => by
    rw [hPc' i]
    exact val_bigIntMulNoReduce_coeff_lt (B := 64) env a b i (limb_lt ha) (limb_lt hb) field_room
  have hSqnb : ∀ i : Fin 7, (Sqn[i.val].eval env).val < 4 * 2 ^ 128 := fun i => by
    rw [hSqn' i]
    exact val_bigIntMulNoReduce_coeff_lt (B := 64) env k _ i (limb_lt hk) (limb_lt hn.1) field_room
  have hrb := limb_lt hr
  refine ⟨fun i => lt_trans (hPcb i) (by norm_num), fun i => ?_, ?_, ?_⟩
  · by_cases hi : i.val < 4
    · rw [sumLow_low Sqn r ⟨i.val, hi⟩]
      have h1 : (Sqn[i.val].eval env).val < 4 * 2 ^ 128 := hSqnb i
      have h2 : (r[i.val].eval env).val < 2 ^ 64 := hrb ⟨i.val, hi⟩
      have h3 := ZMod.val_add_le (Sqn[i.val].eval env) (r[i.val].eval env)
      change (Sqn[i.val].eval env + r[i.val].eval env).val < _
      omega
    · rw [sumLow_high Sqn r i.val i.isLt (by omega)]
      exact lt_trans (hSqnb i) (by norm_num)
  · rw [hPc]
    exact MulMod.polyValue_mul_eq env a b (limb_lt ha) (limb_lt hb) field_room
  · rw [polyValue_sumLow env Sqn r fun i => by
      have h1 : (Sqn[i.val].eval env).val < 4 * 2 ^ 128 := hSqnb ⟨i.val, by omega⟩
      have h2 : (r[i.val].eval env).val < 2 ^ 64 := hrb i
      have : 4 * 2 ^ 128 + 2 ^ 64 < scalarPrime := by decide
      omega]
    rw [hSqn, MulMod.polyValue_mul_eq env k _ (limb_lt hk) (limb_lt hn.1) field_room, hn.2]

theorem productCheck_sound (env : Environment Host) (a b r : Word) (u v w : Fq)
    (ha : LimbsAt env a u) (hb : LimbsAt env b v) (hr : LimbsAt env r w) :
    soundJudge env (productCheck a b r) (fun _ => u * v = w) := by
  unfold productCheck
  apply soundJudge.bind (witnessProgram_sound env _)
  intro k _
  apply soundJudge.bind (normalize_sound env k)
  intro _ hk
  apply soundJudge.bind (witnessedMul_sound env a b)
  intro Pc hPc
  apply soundJudge.bind (witnessedMul_sound env k (constWord q))
  intro Sqn hSqn
  refine soundJudge.weaken (eqViaCarries_sound env Pc (sumLow Sqn r)) fun _ heq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := check_values env a b k r Pc Sqn ha.1 hb.1 hk hr.1 hPc hSqn
  have hid := heq h1 h2
  rw [h3, h4, ha.2, hb.2, hr.2] at hid
  apply ZMod.val_injective
  rw [ZMod.val_mul, hid, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.val_lt]

/-- The quotient witness through its bridge lemma only: unfolding the sealed program,
even in a kernel recheck of a `simp` step, would run it. -/
theorem quotient_complete (env : ProverEnvironment Host) (a b : Word) (u v : Fq)
    (ha : LimbsAt env.toEnvironment a u) (hb : LimbsAt env.toEnvironment b v) :
    completeJudge env (witnessVectorProgram 4 (MulMod.qWitness params.B a b (constWord q)))
      (fun k => BigInt.Normalized 64 (k.map (Expression.eval env.toEnvironment)) ∧
        BigInt.value 64 (k.map (Expression.eval env.toEnvironment)) = u.val * v.val / q) := by
  rw [IRLimbs.witnessVectorProgram_eq_witnessIR]
  refine completeJudge.weaken (witnessIR_complete env _) fun k hk => ?_
  have hn := qWord_valid env.toEnvironment
  have hX : u.val * v.val / q < 2 ^ 256 := by
    have hu := u.val_lt
    have hv := v.val_lt
    have hq : q < 2 ^ 256 := lt_trans q_lt (by norm_num)
    have : u.val * v.val / q < q := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hu hv)
    omega
  have hdig : ∀ i : Fin 4, ((k.map (Expression.eval env.toEnvironment))[i]).val =
      digit (u.val * v.val / q) i.val := by
    intro i
    rw [Fin.getElem_fin, Vector.getElem_map]
    have hki := hk i
    rw [Fin.getElem_fin] at hki
    rw [hki, IRLimbs.toIR_eq, Witgen.WitgenIR.eval, Fin.getElem_fin,
      MulMod.getElem_eval_qWitness params a b (constWord q) env i i.isLt ha.1 hb.1 hn.1
        (by rw [params_B, hn.2]; decide), params_B, ha.2, hb.2, hn.2]
    exact ZMod.val_natCast_of_lt (lt_trans (digit_lt _ _) (by decide : 2^64 < scalarPrime))
  exact ⟨normalized_of_digits hdig, value_of_digits hdig hX⟩

theorem productCheck_complete (env : ProverEnvironment Host) (a b r : Word) (u v w : Fq)
    (ha : LimbsAt env.toEnvironment a u) (hb : LimbsAt env.toEnvironment b v)
    (hr : LimbsAt env.toEnvironment r w) (huv : u * v = w) :
    completeJudge env (productCheck a b r) (fun _ => True) := by
  unfold productCheck
  apply completeJudge.bind (quotient_complete env a b u v ha hb)
  intro k hk
  apply completeJudge.bind (normalize_complete env k hk.1)
  intro _ _
  apply completeJudge.bind (witnessedMul_complete env a b)
  intro Pc hPc
  apply completeJudge.bind (witnessedMul_complete env k (constWord q))
  intro Sqn hSqn
  obtain ⟨h1, h2, h3, h4⟩ := check_values env.toEnvironment a b k r Pc Sqn ha.1 hb.1 hk.1 hr.1
    hPc hSqn
  refine eqViaCarries_complete env Pc (sumLow Sqn r) h1 h2 ?_
  rw [h3, h4, ha.2, hb.2, hr.2, hk.2, ← huv, ZMod.val_mul, Nat.div_add_mod']

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
