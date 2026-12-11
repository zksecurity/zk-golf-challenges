import Solution.BabyJubJubScalarMulFixedBaseBLS12381.AddCorrectness
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Representation
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Judge

/-! Soundness and completeness rules for each primitive, in the representations of
`Representation`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)

theorem params_B : params.B = 64 := rfl

/-! ## Single operations -/

theorem witnessExpr_sound (env : Environment Host) (e : Wire) :
    soundJudge env (Circuit.witnessField (.expr e)) (fun _ => True) := by
  intro n h
  simp only [circuit_norm] at h ⊢

theorem witnessExpr_complete (env : ProverEnvironment Host) (e : Wire) :
    completeJudge env (Circuit.witnessField (.expr e))
      (fun v => v.eval env.toEnvironment = e.eval env.toEnvironment) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

theorem eq_sound (env : Environment Host) (x y : Wire) :
    soundJudge env (x === y) (fun _ => x.eval env = y.eval env) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

theorem eq_complete (env : ProverEnvironment Host) (x y : Wire)
    (hxy : x.eval env.toEnvironment = y.eval env.toEnvironment) :
    completeJudge env (x === y) (fun _ => True) := by
  intro n _
  simp only [circuit_norm]
  exact hxy

theorem witnessIR_sound (env : Environment Host) (ir : Witgen.WitgenIR Host 4) :
    soundJudge env (witnessIR (fields 4) ir) (fun _ => True) := by
  intro n h
  simp only [circuit_norm] at h ⊢

theorem witnessIR_complete (env : ProverEnvironment Host) (ir : Witgen.WitgenIR Host 4) :
    completeJudge env (witnessIR (fields 4) ir)
      (fun v => ∀ i : Fin 4, (v[i]).eval env.toEnvironment = (ir.eval env)[i]) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

theorem normalize_sound (env : Environment Host) (x : Word) :
    soundJudge env (assertion (Normalize.circuit params) x)
      (fun _ => BigInt.Normalized 64 (x.map (Expression.eval env))) := by
  intro n h
  simp only [circuit_norm, Normalize.circuit, Normalize.Assumptions, Normalize.Spec] at h ⊢
  exact h

theorem normalize_complete (env : ProverEnvironment Host) (x : Word)
    (hx : BigInt.Normalized 64 (x.map (Expression.eval env.toEnvironment))) :
    completeJudge env (assertion (Normalize.circuit params) x) (fun _ => True) := by
  intro n _
  simp only [circuit_norm, Normalize.circuit, Normalize.Assumptions, Normalize.Spec]
  exact hx

theorem qWord_valid (env : Environment Host) :
    BigInt.Normalized 64 ((constWord q).map (Expression.eval env)) ∧
      BigInt.value 64 ((constWord q).map (Expression.eval env)) = q :=
  constWord_valid env q (lt_trans q_lt (by decide))

theorem lessThan_sound (env : Environment Host) (x : Word)
    (hx : BigInt.Normalized 64 (x.map (Expression.eval env))) :
    soundJudge env (assertion (LessThan.circuit params) ⟨x, constWord q⟩)
      (fun _ => BigInt.value 64 (x.map (Expression.eval env)) < q) := by
  intro n h
  simp only [circuit_norm, LessThan.circuit, LessThan.Assumptions, LessThan.Spec] at h ⊢
  have hq := qWord_valid env
  have := h ⟨hx, hq.1⟩
  rwa [params_B, hq.2] at this

theorem lessThan_complete (env : ProverEnvironment Host) (x : Word)
    (hx : BigInt.Normalized 64 (x.map (Expression.eval env.toEnvironment)))
    (hlt : BigInt.value 64 (x.map (Expression.eval env.toEnvironment)) < q) :
    completeJudge env (assertion (LessThan.circuit params) ⟨x, constWord q⟩) (fun _ => True) := by
  intro n _
  simp only [circuit_norm, LessThan.circuit, LessThan.Assumptions, LessThan.Spec]
  have hq := qWord_valid env.toEnvironment
  rw [params_B, hq.2]
  exact ⟨⟨hx, hq.1⟩, hlt⟩

/-! ## Representation-level rules -/

theorem unpack_sound (env : Environment Host) (x : Wire) (a : Fq) (hx : ScalarAt env x a) :
    soundJudge env (unpack x) (fun z => LimbsAt env z a) := by
  intro n h
  simp only [unpack, circuit_norm, Gadgets.toBits] at h ⊢
  exact unpack_rep env _ _ a hx h.2

theorem unpack_complete (env : ProverEnvironment Host) (x : Wire) (a : Fq)
    (hx : ScalarAt env.toEnvironment x a) :
    completeJudge env (unpack x) (fun z => LimbsAt env.toEnvironment z a) := by
  intro n h
  simp only [unpack, circuit_norm, Gadgets.toBits] at h ⊢
  have ha : (x.eval env.toEnvironment).val < 2^254 := hx.lt
  exact ⟨unpack_rep env.toEnvironment _ _ a hx (h ha).2, ha⟩

private theorem mulAssumptions (env : Environment Host) (x y : Word) (a b : Fq)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b) :
    (MulMod.circuit params).Assumptions ⟨x.map (Expression.eval env),
      y.map (Expression.eval env), (constWord q).map (Expression.eval env)⟩ := by
  have hm := qWord_valid env
  refine ⟨hx.1, hy.1, hm.1, ?_, ?_, ?_⟩
  · change BigInt.value 64 (x.map _) < BigInt.value 64 ((constWord _).map _)
    rw [hx.2, hm.2]
    exact a.val_lt
  · change BigInt.value 64 (y.map _) < BigInt.value 64 ((constWord _).map _)
    rw [hy.2, hm.2]
    exact b.val_lt
  · change 0 < BigInt.value 64 ((constWord _).map _)
    rw [hm.2]
    decide

private theorem mulOutput (env : Environment Host) (x y z : Word) (a b : Fq)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b)
    (h : (MulMod.circuit params).Spec ⟨x.map (Expression.eval env), y.map (Expression.eval env),
          (constWord q).map (Expression.eval env)⟩ (z.map (Expression.eval env))) :
    LimbsAt env z (a*b) := by
  refine ⟨h.1, ?_⟩
  have hm := qWord_valid env
  have hr := h.2
  change BigInt.value 64 (z.map _) = BigInt.value 64 (x.map _) * BigInt.value 64 (y.map _) %
    BigInt.value 64 ((constWord q).map _) at hr
  rw [hx.2, hy.2, hm.2] at hr
  simpa [ZMod.val_mul] using hr

theorem mul_sound (env : Environment Host) (x y : Word) (a b : Fq)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b) :
    soundJudge env (mul x y) (fun z => LimbsAt env z (a*b)) := by
  intro n h
  simp only [mul, circuit_norm] at h ⊢
  have ha := mulAssumptions env x y a b hx hy
  exact ⟨mulOutput env x y _ a b hx hy (h ha), Or.inr ha⟩

theorem mul_complete (env : ProverEnvironment Host) (x y : Word) (a b : Fq)
    (hx : LimbsAt env.toEnvironment x a) (hy : LimbsAt env.toEnvironment y b) :
    completeJudge env (mul x y) (fun z => LimbsAt env.toEnvironment z (a*b)) := by
  intro n h
  simp only [mul, circuit_norm] at h ⊢
  have ha := mulAssumptions env.toEnvironment x y a b hx hy
  exact ⟨mulOutput env.toEnvironment x y _ a b hx hy (h ha), ha⟩

theorem add_sound (env : Environment Host) (x y : Wire) (a b : Fq) (hx : ScalarAt env x a)
    (hy : ScalarAt env y b) :
    soundJudge env (add x y) (fun z => ScalarAt env z (a+b)) := by
  intro n h
  have hxy : (x.eval env).val < q ∧ (y.eval env).val < q := ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have prf := packedAdd_soundness n env (x,y) (x.eval env, y.eval env) (by simp [circuit_norm])
    hxy h
  refine ⟨?_, prf.2⟩
  unfold ScalarAt
  rw [ZMod.val_add, ← hx, ← hy]
  rw [← ElaboratedCircuit.output_eq] at prf
  simpa only [circuit_norm, packedAdd] using prf.1

theorem add_complete (env : ProverEnvironment Host) (x y : Wire) (a b : Fq)
    (hx : ScalarAt env.toEnvironment x a) (hy : ScalarAt env.toEnvironment y b) :
    completeJudge env (add x y) (fun z => ScalarAt env.toEnvironment z (a+b)) := by
  intro n hw
  let ev := env.toEnvironment
  have hxy : (x.eval ev).val < q ∧ (y.eval ev).val < q := ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have hc := packedAdd_completeness n env (x,y) hw (x.eval ev, y.eval ev)
    (by simp [circuit_norm, ev]) hxy
  refine ⟨?_, hc⟩
  apply (add_sound ev x y a b hx hy n ?_).1
  simp only [packedAdd, add, Gadgets.toBits, constWire, circuit_norm] at hc hw ⊢
  exact ⟨hc.1, hc.2.1, hw.2.2 hc.2.2⟩

theorem val_sub_eq (a b : Fq) : (a - b).val = (a.val + (q - b.val)) % q := by
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rfl

theorem sub_sound (env : Environment Host) (x y : Wire) (a b : Fq) (hx : ScalarAt env x a)
    (hy : ScalarAt env y b) :
    soundJudge env (sub x y) (fun z => ScalarAt env z (a-b)) := by
  intro n h
  have hxy : (x.eval env).val < q ∧ (y.eval env).val < q := ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have prf := packedSub_soundness n env (x,y) (x.eval env, y.eval env) (by simp [circuit_norm])
    hxy h
  refine ⟨?_, prf.2⟩
  unfold ScalarAt
  rw [val_sub_eq, ← hx, ← hy]
  rw [← ElaboratedCircuit.output_eq] at prf
  simpa only [circuit_norm, packedSub] using prf.1

theorem sub_complete (env : ProverEnvironment Host) (x y : Wire) (a b : Fq)
    (hx : ScalarAt env.toEnvironment x a) (hy : ScalarAt env.toEnvironment y b) :
    completeJudge env (sub x y) (fun z => ScalarAt env.toEnvironment z (a-b)) := by
  intro n hw
  let ev := env.toEnvironment
  have hxy : (x.eval ev).val < q ∧ (y.eval ev).val < q := ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have hc := packedSub_completeness n env (x,y) hw (x.eval ev, y.eval ev)
    (by simp [circuit_norm, ev]) hxy
  refine ⟨?_, hc⟩
  apply (sub_sound ev x y a b hx hy n ?_).1
  simp only [packedSub, sub, Gadgets.toBits, constWire, circuit_norm] at hc hw ⊢
  exact ⟨hc.1, hc.2.1, hw.2.2 hc.2.2⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
