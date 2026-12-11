import Solution.PoseidonBN254BLS12381.Baseline

namespace Solution.PoseidonBN254BLS12381.Baseline
open Specs.BLS12381Fr
open Challenge.Instances.PoseidonBN254BLS12381.Interface

/-- The modular adder viewed as a two-input Clean circuit. -/
def packedAdd (input : Var fieldPair Host) : Circuit Host (Var field Host) := add input.1 input.2
instance : ElaboratedCircuit Host fieldPair field packedAdd := by
  unfold packedAdd add
  elaborate_circuit

private abbrev q := ZkGolfPoseidon.modulus

/-- A negative difference of magnitude at most q wraps above the range check. -/
private theorem nonnegative_difference (a b : Host) (h : (a-b).val < 2^254)
    (bound : b.val ≤ a.val + q) : b.val ≤ a.val := by
  by_contra! neg
  have hv := ZMod.val_sub (le_of_lt neg)
  have : NeZero (b-a) := ⟨fun e => by rw [e] at hv; change 0 = _ at hv; omega⟩
  rw [show a-b = -(b-a) by ring, ZMod.val_neg_of_ne_zero, hv] at h
  have : 2^254 + q < scalarPrime := by decide
  omega

theorem packedAdd_soundness :
    Soundness Host packedAdd (fun input => input.1.val < q ∧ input.2.val < q)
      (fun input out => out.val = (input.1.val + input.2.val) % q) := by
  circuit_proof_start [packedAdd, add, Gadgets.toBits, constWire]
  subst input
  let x : Host := Expression.eval env input_var.1
  let y : Host := Expression.eval env input_var.2
  let c : Host := env.get i₀
  let d : Host := env.get (i₀+1)
  let qh : Host := q
  let qm : Host := (q-1 : Nat)
  rw [← ElaboratedCircuit.output_eq]
  simp only [packedAdd, add, circuit_norm, constWire]
  change (x+y-c*qh).val = (x.val+y.val)%q
  have cb : c = 0 ∨ c = 1 := by simpa [sub_eq_zero] using mul_eq_zero.mp h_holds.1
  obtain ⟨hx, hy⟩ := h_assumptions
  change x.val < q at hx
  change y.val < q at hy
  have h₁ : 2*q < scalarPrime := by decide
  have hq : qh.val = q := ZMod.val_natCast_of_lt (by decide)
  have hqm : qm.val = q-1 := ZMod.val_natCast_of_lt (by decide)
  have hs : (x+y).val = x.val+y.val := ZMod.val_add_of_lt (by omega)
  have he : c * ((x+y-qh) - (qm-(x+y))) = d - (qm-(x+y)) := h_holds.2.1
  have hd : d.val < 2^254 := h_holds.2.2.1
  rcases cb with hc | hc
  · simp only [hc, zero_mul] at he
    rw [sub_eq_zero.mp he.symm] at hd
    have hn := nonnegative_difference qm (x+y) hd (by rw [hs, hqm]; omega)
    rw [hs,hqm] at hn
    rw [hc,zero_mul,sub_zero,hs,Nat.mod_eq_of_lt (by omega)]
  · simp only [hc, one_mul, sub_left_inj] at he
    rw [← he] at hd
    have hn := nonnegative_difference (x+y) qh hd (by rw [hs,hq]; omega)
    rw [hc,one_mul,ZMod.val_sub hn,hs,hq]
    rw [hs,hq] at hn
    rw [Nat.mod_eq_sub_mod hn,Nat.mod_eq_of_lt (by omega)]

theorem packedAdd_completeness :
    Completeness Host packedAdd (fun input => input.1.val < q ∧ input.2.val < q) := by
  circuit_proof_start [packedAdd, add, Gadgets.toBits, constWire]
  subst input
  let x : Host := Expression.eval env.toEnvironment input_var.1
  let y : Host := Expression.eval env.toEnvironment input_var.2
  let qh : Host := q
  let qm : Host := (q-1 : Nat)
  have h₁ : 2*q < scalarPrime := by decide
  have h₂ : q < 2^254 := by decide
  obtain ⟨hx, hy⟩ := h_assumptions
  change x.val < q at hx
  change y.val < q at hy
  have hs : (x+y).val = x.val + y.val := ZMod.val_add_of_lt (by omega)
  have hq : qh.val = q := ZMod.val_natCast_of_lt (by decide)
  have hqm : qm.val = q-1 := ZMod.val_natCast_of_lt (by decide)
  have hc := h_env.1
  change env.get i₀ = (if decide ((x+y).val < qh.val) = true then 0 else 1 : Host) at hc
  rw [hs, hq] at hc
  have hd := h_env.2.1
  change env.get (i₀+1) = qm-(x+y) + env.get i₀ * ((x+y-qh) - (qm-(x+y))) at hd
  change env.get i₀ * (env.get i₀ - 1) = 0 ∧
      env.get i₀ * ((x+y-qh) - (qm-(x+y))) = env.get (i₀+1) - (qm-(x+y)) ∧
      (env.get (i₀+1)).val < 2^254
  rw [hd]
  by_cases h : x.val + y.val < q
  · simp [h] at hc
    simp only [hc,zero_mul,add_zero,sub_self,true_and]
    rw [ZMod.val_sub (by rw [hqm,hs]; omega),hqm,hs]
    omega
  · simp [h] at hc
    simp only [hc,one_mul,sub_self,mul_zero,add_sub_cancel,true_and]
    rw [ZMod.val_sub (by rw [hs,hq]; omega),hs,hq]
    omega

/-- The chosen reduction bit yields the unique canonical residue on every
satisfying assignment, and the structured witness attains it. -/
def packedAddCircuit : FormalCircuit Host fieldPair field where
  main := packedAdd
  Assumptions input := input.1.val < ZkGolfPoseidon.modulus ∧ input.2.val < ZkGolfPoseidon.modulus
  Spec input out := out.val = (input.1.val + input.2.val) % ZkGolfPoseidon.modulus
  soundness := packedAdd_soundness
  completeness := packedAdd_completeness

end Solution.PoseidonBN254BLS12381.Baseline
