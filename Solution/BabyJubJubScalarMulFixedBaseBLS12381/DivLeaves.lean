import Solution.BabyJubJubScalarMulFixedBaseBLS12381.ProductLeaves

/-! Soundness and completeness rules for the bit-controlled select and the zero-guarded
division. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)

/-! ## Select -/

theorem muxLimb_sound (env : Environment Host) (b s t : Wire) (β : Bool) (hb : BitAt env b β) :
    soundJudge env (muxLimb b s t)
      (fun o => o.eval env = if β then s.eval env else t.eval env) := by
  intro n h
  simp only [muxLimb, circuit_norm] at h ⊢
  unfold BitAt at hb
  cases β
  · simp only [hb, Bool.false_eq_true, ite_false, zero_mul] at h ⊢
    exact (sub_eq_zero.mp h.symm)
  · simp only [hb, ite_true, one_mul] at h ⊢
    exact (sub_left_inj.mp h).symm

theorem muxLimb_complete (env : ProverEnvironment Host) (b s t : Wire) (β : Bool)
    (hb : BitAt env.toEnvironment b β) :
    completeJudge env (muxLimb b s t)
      (fun o => o.eval env.toEnvironment =
        if β then s.eval env.toEnvironment else t.eval env.toEnvironment) := by
  intro n h
  simp only [muxLimb, circuit_norm] at h ⊢
  unfold BitAt at hb
  cases β
  · simp only [hb, Bool.false_eq_true, ite_false, zero_mul, zero_ne_one, decide_false] at h ⊢
    rw [h, sub_self]
    exact ⟨rfl, rfl⟩
  · simp only [hb, ite_true, one_mul, decide_true] at h ⊢
    rw [h]
    exact ⟨rfl, rfl⟩

/-- A limb word is read only through the values of its limbs. -/
theorem LimbsAt.of_map {env : Environment Host} {x y : Word} {v : Fq}
    (hm : x.map (Expression.eval env) = y.map (Expression.eval env)) (h : LimbsAt env y v) :
    LimbsAt env x v := by
  unfold LimbsAt at h ⊢
  rw [hm]
  exact h

private theorem selected {env : Environment Host} {β : Bool} {s t : Word} {o0 o1 o2 o3 : Wire}
    (h0 : o0.eval env = if β then s[0].eval env else t[0].eval env)
    (h1 : o1.eval env = if β then s[1].eval env else t[1].eval env)
    (h2 : o2.eval env = if β then s[2].eval env else t[2].eval env)
    (h3 : o3.eval env = if β then s[3].eval env else t[3].eval env) :
    (#v[o0, o1, o2, o3] : Word).map (Expression.eval env) =
      (if β then s else t).map (Expression.eval env) := by
  ext i hi
  simp only [Vector.getElem_map]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> cases β <;> assumption

theorem select_sound (env : Environment Host) (b : Wire) (s t : Word) (β : Bool) (u v : Fq)
    (hb : BitAt env b β) (hs : LimbsAt env s u) (ht : LimbsAt env t v) :
    soundJudge env (select b s t) (fun o => LimbsAt env o (if β then u else v)) := by
  unfold select
  apply soundJudge.bind (muxLimb_sound env b _ _ β hb)
  intro o0 h0
  apply soundJudge.bind (muxLimb_sound env b _ _ β hb)
  intro o1 h1
  apply soundJudge.bind (muxLimb_sound env b _ _ β hb)
  intro o2 h2
  apply soundJudge.bind (muxLimb_sound env b _ _ β hb)
  intro o3 h3
  apply soundJudge.pure
  apply LimbsAt.of_map (selected h0 h1 h2 h3)
  cases β
  · exact ht
  · exact hs

theorem select_complete (env : ProverEnvironment Host) (b : Wire) (s t : Word) (β : Bool)
    (u v : Fq) (hb : BitAt env.toEnvironment b β) (hs : LimbsAt env.toEnvironment s u)
    (ht : LimbsAt env.toEnvironment t v) :
    completeJudge env (select b s t)
      (fun o => LimbsAt env.toEnvironment o (if β then u else v)) := by
  unfold select
  apply completeJudge.bind (muxLimb_complete env b _ _ β hb)
  intro o0 h0
  apply completeJudge.bind (muxLimb_complete env b _ _ β hb)
  intro o1 h1
  apply completeJudge.bind (muxLimb_complete env b _ _ β hb)
  intro o2 h2
  apply completeJudge.bind (muxLimb_complete env b _ _ β hb)
  intro o3 h3
  apply completeJudge.pure
  apply LimbsAt.of_map (selected h0 h1 h2 h3)
  cases β
  · exact ht
  · exact hs

/-! ## Zero test -/

theorem isZero_sound (env : Environment Host) (x : Wire) :
    soundJudge env (isZero x) (fun z => z.eval env = if x.eval env = 0 then 1 else 0) := by
  intro n h
  simp only [isZero, circuit_norm] at h ⊢
  split_ifs with hx
  · rw [hx, zero_mul] at h
    exact (sub_eq_zero.mp h.1.symm).symm
  · exact (mul_eq_zero.mp h.2).resolve_left hx

theorem isZero_complete (env : ProverEnvironment Host) (x : Wire) :
    completeJudge env (isZero x)
      (fun z => z.eval env.toEnvironment = if x.eval env.toEnvironment = 0 then 1 else 0) := by
  intro n h
  simp only [isZero, circuit_norm] at h ⊢
  obtain ⟨hinv, hz⟩ := h
  rw [hz, hinv]
  by_cases hx : Expression.eval env.toEnvironment x = 0
  · simp [hx]
  · simp [hx]

/-! ## Division -/

/-- The guarded denominator: one in place of zero, otherwise unchanged. -/
def guard (b : Fq) : Fq := b + if b = 0 then 1 else 0

theorem eval_eq_zero_iff {env : Environment Host} {x : Wire} {b : Fq} (hx : ScalarAt env x b) :
    x.eval env = 0 ↔ b = 0 := by
  unfold ScalarAt at hx
  constructor
  · intro h
    rw [h, ZMod.val_zero] at hx
    exact (ZMod.val_eq_zero b).mp hx.symm
  · intro h
    rw [h, ZMod.val_zero] at hx
    exact (ZMod.val_eq_zero _).mp hx

theorem guard_rep {env : Environment Host} {den z : Wire} {b : Fq} (hd : ScalarAt env den b)
    (hz : z.eval env = if den.eval env = 0 then 1 else 0) :
    ScalarAt env (den + z) (guard b) := by
  unfold guard
  change (den.eval env + z.eval env).val = _
  rw [hz]
  by_cases h : b = 0
  · have h' : den.eval env = 0 := (eval_eq_zero_iff hd).mpr h
    simp only [h', h, ite_true, zero_add]
    rw [ZMod.val_one, ZMod.val_one]
  · have h' : den.eval env ≠ 0 := fun e => h ((eval_eq_zero_iff hd).mp e)
    simp only [h', h, ite_false, add_zero]
    exact hd

/-- A canonical packed value equals the cast of its representative. -/
theorem eval_eq_cast {env : Environment Host} {x : Wire} {a : Fq} (hx : ScalarAt env x a) :
    x.eval env = ((a.val : ℕ) : Host) := by
  rw [← hx, ZMod.natCast_zmod_val]

/-- The value the guarded numerator holds. -/
def guardNum (a b : Fq) : Fq := if b = 0 then 0 else a

/-- The guarded check pins the quotient, including the zero-denominator case. -/
private theorem guard_cancel {a b o : Fq} (h : guard b * o = guardNum a b) : o = a * b⁻¹ := by
  unfold guard guardNum at h
  by_cases hb : b = 0
  · simp only [hb, ite_true, zero_add, one_mul] at h
    rw [h, hb, inv_zero, mul_zero]
  · simp only [hb, ite_false, add_zero] at h
    rw [← h, mul_comm b o, mul_assoc, mul_inv_cancel₀ hb, mul_one]

/-- The guarded numerator represents `num` off zero and zero at a zero denominator. -/
private theorem guardNum_rep {env : Environment Host} {num den z ns : Wire} {a b : Fq}
    (hn : ScalarAt env num a) (hd : ScalarAt env den b)
    (hz : z.eval env = if den.eval env = 0 then 1 else 0)
    (hns : z.eval env * num.eval env = num.eval env - ns.eval env) :
    ScalarAt env ns (guardNum a b) := by
  unfold guardNum
  by_cases h : b = 0
  · have h' : den.eval env = 0 := (eval_eq_zero_iff hd).mpr h
    rw [hz, if_pos h', one_mul] at hns
    have h0 : ns.eval env = 0 := by linear_combination hns
    unfold ScalarAt
    rw [h0, if_pos h, ZMod.val_zero, ZMod.val_zero]
  · have h' : den.eval env ≠ 0 := fun e => h ((eval_eq_zero_iff hd).mp e)
    rw [hz, if_neg h', zero_mul] at hns
    have h0 : ns.eval env = num.eval env := by linear_combination hns
    unfold ScalarAt
    rw [h0, if_neg h]
    exact hn

theorem div_sound (env : Environment Host) (num den : Wire) (a b : Fq)
    (hn : ScalarAt env num a) (hd : ScalarAt env den b) :
    soundJudge env (div num den) (fun out => LimbsAt env out (a * b⁻¹)) := by
  unfold div
  apply soundJudge.bind (isZero_sound env den)
  intro z hz
  apply soundJudge.bind (witnessExpr_sound env _)
  intro ns _
  apply soundJudge.bind (eq_sound env _ _)
  intro _ hns
  apply soundJudge.bind (witnessIR_sound env _)
  intro out _
  apply soundJudge.bind (normalize_sound env out)
  intro _ hnorm
  apply soundJudge.bind (lessThan_sound env out hnorm)
  intro _ hlt
  apply soundJudge.bind (unpack_sound env _ _ (guard_rep hd hz))
  intro dl hdl
  have hns' : z.eval env * num.eval env = num.eval env - ns.eval env := by
    simpa only [circuit_norm] using hns
  apply soundJudge.bind (unpack_sound env _ _ (guardNum_rep hn hd hz hns'))
  intro nl hnl
  have hout : LimbsAt env out ((BigInt.value 64 (out.map (Expression.eval env)) : ℕ) : Fq) :=
    ⟨hnorm, by rw [ZMod.val_natCast_of_lt hlt]⟩
  apply soundJudge.bind (productCheck_sound env dl out nl _ _ _ hdl hout hnl)
  intro _ hprod
  apply soundJudge.pure
  refine LimbsAt.of_map rfl ⟨hnorm, ?_⟩
  rw [← guard_cancel hprod, ZMod.val_natCast_of_lt hlt]

private theorem guard_quotient (a b : Fq) : guardNum a b * (guard b)⁻¹ = a * b⁻¹ := by
  unfold guardNum guard
  by_cases h : b = 0
  · simp [h]
  · simp [h]

private theorem guard_product (a b : Fq) : guard b * (a * b⁻¹) = guardNum a b := by
  unfold guardNum guard
  by_cases h : b = 0
  · simp [h]
  · simp only [h, ite_false, add_zero]
    rw [mul_comm a, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem quotient_limbs (env : ProverEnvironment Host) (ns ds : Wire) (u v : Fq)
    (hns : ScalarAt env.toEnvironment ns u) (hds : ScalarAt env.toEnvironment ds v)
    (out : Word) (hout : ∀ i : Fin 4,
      (out[i]).eval env.toEnvironment = ((quotientIR ns ds).eval env)[i]) :
    LimbsAt env.toEnvironment out (u * v⁻¹) := by
  have h256 : q < 2 ^ 256 := lt_trans q_lt (by norm_num)
  have hQ : quotientNat ((ns.eval env.toEnvironment).val % 2 ^ 256)
      ((ds.eval env.toEnvironment).val % 2 ^ 256) = (u * v⁻¹).val := by
    unfold ScalarAt at hns hds
    rw [hns, hds, Nat.mod_eq_of_lt (lt_trans u.val_lt h256),
      Nat.mod_eq_of_lt (lt_trans v.val_lt h256)]
    simp only [quotientNat, ZMod.natCast_zmod_val]
  have hdig : ∀ i : Fin 4, ((out.map (Expression.eval env.toEnvironment))[i]).val =
      digit (u * v⁻¹).val i.val := by
    intro i
    rw [Fin.getElem_fin, Vector.getElem_map]
    have := hout i
    rw [Fin.getElem_fin] at this
    rw [this, eval_quotientIR]
    unfold quotientValue
    rw [Fin.getElem_fin, Vector.getElem_ofFn, hQ]
    exact ZMod.val_natCast_of_lt (lt_trans (digit_lt _ _) (by decide : 2^64 < scalarPrime))
  exact ⟨normalized_of_digits hdig, value_of_digits hdig (lt_trans (ZMod.val_lt _) h256)⟩

theorem div_complete (env : ProverEnvironment Host) (num den : Wire) (a b : Fq)
    (hn : ScalarAt env.toEnvironment num a) (hd : ScalarAt env.toEnvironment den b) :
    completeJudge env (div num den) (fun out => LimbsAt env.toEnvironment out (a * b⁻¹)) := by
  unfold div
  apply completeJudge.bind (isZero_complete env den)
  intro z hz
  have hz' : z.eval env.toEnvironment = if b = 0 then 1 else 0 := by
    rw [hz]
    exact if_congr (eval_eq_zero_iff hd) rfl rfl
  apply completeJudge.bind (witnessExpr_complete env _)
  intro ns hns
  have hns' : ns.eval env.toEnvironment = (((guardNum a b).val : ℕ) : Host) := by
    simp only [circuit_norm] at hns
    rw [hns, hz', eval_eq_cast hn]
    unfold guardNum
    split_ifs <;> simp
  have hnsRep : ScalarAt env.toEnvironment ns (guardNum a b) := by
    unfold ScalarAt
    rw [hns', ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt _) (lt_trans q_lt width_lt))]
  refine completeJudge.bind (eq_complete env _ _ ?_) ?_
  · simp only [circuit_norm]
    rw [hns', hz', eval_eq_cast hn]
    unfold guardNum
    split_ifs <;> simp
  intro _ _
  apply completeJudge.bind (witnessIR_complete env _)
  intro out hout
  have hds := guard_rep hd hz
  have hlimbs := quotient_limbs env ns (den + z) _ _ hnsRep hds out hout
  rw [guard_quotient] at hlimbs
  apply completeJudge.bind (normalize_complete env out hlimbs.1)
  intro _ _
  apply completeJudge.bind (lessThan_complete env out hlimbs.1 (by rw [hlimbs.2]; exact ZMod.val_lt _))
  intro _ _
  apply completeJudge.bind (unpack_complete env _ _ hds)
  intro dl hdl
  apply completeJudge.bind (unpack_complete env _ _ hnsRep)
  intro nl hnl
  exact completeJudge.bind (productCheck_complete env dl out nl _ _ _ hdl hlimbs hnl
    (guard_product a b)) fun _ _ => completeJudge.pure _ hlimbs

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
