import Solution.PoseidonBN254BLS12381.AddCorrectness
import Solution.PoseidonBN254BLS12381.Representation
import Solution.PoseidonBN254BLS12381.Judge

namespace Solution.PoseidonBN254BLS12381.Baseline

open Challenge.Instances.PoseidonBN254BLS12381.Interface
open Solution.PoseidonBN254BLS12381
abbrev Fr := Specs.Poseidon.F
local instance : NeZero Specs.Poseidon.BN254_PRIME := ⟨by decide⟩

theorem unpack_sound (env : Environment Host) (x : Wire) (a : Fr) (hx : ScalarAt env x a) :
    soundJudge env (unpack x) (fun z => LimbsAt env z a) := by
  intro n h
  simp only [unpack, circuit_norm, Gadgets.toBits] at h ⊢
  exact unpack_rep env _ _ a hx h.2

theorem unpack_complete (env : ProverEnvironment Host) (x : Wire) (a : Fr)
    (hx : ScalarAt env.toEnvironment x a) :
    completeJudge env (unpack x) (fun z => LimbsAt env.toEnvironment z a) := by
  intro n h
  simp only [unpack, circuit_norm, Gadgets.toBits] at h ⊢
  have ha : (x.eval env.toEnvironment).val < 2^254 := hx ▸ lt_trans a.val_lt (by decide)
  exact ⟨unpack_rep env.toEnvironment _ _ a hx (h ha).2, ha⟩

private theorem mulAssumptions (env : Environment Host) (x y : Word) (a b : Fr)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b) :
    (MulMod.circuit params).Assumptions ⟨x.map (Expression.eval env), y.map (Expression.eval env),
      (constWord ZkGolfPoseidon.modulus).map (Expression.eval env)⟩ := by
  have hm := constWord_valid env ZkGolfPoseidon.modulus (by decide)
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

private theorem mulOutput (env : Environment Host) (x y z : Word) (a b : Fr)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b)
    (h : (MulMod.circuit params).Spec ⟨x.map (Expression.eval env), y.map (Expression.eval env),
          (constWord ZkGolfPoseidon.modulus).map (Expression.eval env)⟩ (z.map (Expression.eval env))) :
    ScalarAt env (pack z) (a*b) := by
  apply pack_rep
  refine ⟨h.1, ?_⟩
  have hm := constWord_valid env ZkGolfPoseidon.modulus (by decide)
  have hr := h.2
  change BigInt.value 64 (z.map _) = BigInt.value 64 (x.map _) * BigInt.value 64 (y.map _) %
    BigInt.value 64 ((constWord ZkGolfPoseidon.modulus).map _) at hr
  rw [hx.2, hy.2, hm.2] at hr
  simpa [ZMod.val_mul] using hr

theorem mulWords_sound (env : Environment Host) (x y : Word) (a b : Fr)
    (hx : LimbsAt env x a) (hy : LimbsAt env y b) :
    soundJudge env (mulWords x y) (fun z => ScalarAt env z (a*b)) := by
  intro n h
  simp only [mulWords, circuit_norm] at h ⊢
  have ha := mulAssumptions env x y a b hx hy
  exact ⟨mulOutput env x y _ a b hx hy (h ha), Or.inr ha⟩

theorem mulWords_complete (env : ProverEnvironment Host) (x y : Word) (a b : Fr)
    (hx : LimbsAt env.toEnvironment x a) (hy : LimbsAt env.toEnvironment y b) :
    completeJudge env (mulWords x y) (fun z => ScalarAt env.toEnvironment z (a*b)) := by
  intro n h
  simp only [mulWords, circuit_norm] at h ⊢
  have ha := mulAssumptions env.toEnvironment x y a b hx hy
  exact ⟨mulOutput env.toEnvironment x y _ a b hx hy (h ha), ha⟩

theorem add_sound (env : Environment Host) (x y : Wire) (a b : Fr) (hx : ScalarAt env x a) (hy : ScalarAt env y b) :
    soundJudge env (add x y) (fun z => ScalarAt env z (a+b)) := by
  intro n h
  have hxy : (x.eval env).val < ZkGolfPoseidon.modulus ∧ (y.eval env).val < ZkGolfPoseidon.modulus :=
    ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have prf := packedAdd_soundness n env (x,y) (x.eval env, y.eval env) (by simp [circuit_norm]) hxy h
  refine ⟨?_, prf.2⟩
  unfold ScalarAt
  rw [ZMod.val_add, ← hx, ← hy]
  rw [← ElaboratedCircuit.output_eq] at prf
  simpa only [circuit_norm, packedAdd] using prf.1

theorem add_complete (env : ProverEnvironment Host) (x y : Wire) (a b : Fr)
    (hx : ScalarAt env.toEnvironment x a) (hy : ScalarAt env.toEnvironment y b) :
    completeJudge env (add x y) (fun z => ScalarAt env.toEnvironment z (a+b)) := by
  intro n hw
  let ev := env.toEnvironment
  have hxy : (x.eval ev).val < ZkGolfPoseidon.modulus ∧ (y.eval ev).val < ZkGolfPoseidon.modulus :=
    ⟨hx ▸ a.val_lt, hy ▸ b.val_lt⟩
  have hc := packedAdd_completeness n env (x,y) hw (x.eval ev, y.eval ev) (by simp [circuit_norm, ev]) hxy
  refine ⟨?_, hc⟩
  apply (add_sound ev x y a b hx hy n ?_).1
  simp only [packedAdd, add, Gadgets.toBits, constWire, circuit_norm] at hc hw ⊢
  exact ⟨hc.1, hc.2.1, hw.2.2 hc.2.2⟩

end Solution.PoseidonBN254BLS12381.Baseline
