import Solution.PoseidonBN254GF2.BuilderSemantics
import Solution.PoseidonBN254GF2.WordSemantics
import Solution.PoseidonBN254GF2.Netlist

namespace Solution.PoseidonBN254GF2

open Challenge.F2Bits Challenge.Instances.PoseidonBN254GF2.Interface
open Binary Builder

private def readBit (a : K) : Bool := decide (a.val = 1)

private theorem field_bit (a : K) : a = if readBit a then 1 else 0 := by
  have hi := ZMod.val_lt a
  change a.val < 2 at hi
  have h : a.val = 0 ∨ a.val = 1 := by omega
  have ha := (ZMod.natCast_zmod_val a).symm
  rcases h with h | h <;> simpa [readBit, h] using ha

private theorem readBit_nat (a : K) : (readBit a).toNat = a.val := by
  have hi := ZMod.val_lt a
  change a.val < 2 at hi
  by_cases h : a.val = 1
  · simp [readBit, h]
  · have : a.val = 0 := by omega
    simp [readBit, this]

private def bits (word : Vector K 254) : Word Bool := word.map readBit

private theorem value_bits (w : Vector K 254) : value (bits w) = toNat w := by
  unfold value prefixValue toNat wordAt
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [wireAt_bool_get _ _ hi']
  simp [bits, bitAt, hi', readBit_nat, Nat.mul_comm]

private abbrev HashRule := ∀ {xs t : Array K} {a b : Word W} {u v : Word Bool},
  (∀ i : Fin 254, Represents t a[i] u[i]) → (∀ i : Fin 254, Represents t b[i] v[i]) →
  Runs xs t (Binary.hash (gates xs.size) a b)
    (fun ws out => ∀ i : Fin 254, Represents ws out[i] ((Binary.hash boolGates u v).run)[i])

private theorem representedWire {xs : Array K} {i : Nat} (hi : i < xs.size) :
    Represents xs (.wire i) (readBit xs[i]) := by
  intro more
  change ((xs ++ more)[i]?).getD 0 = if readBit xs[i] then 1 else 0
  simpa [Array.getElem?_append, hi] using field_bit xs[i]

attribute [local irreducible] Binary.hash

private theorem layout_expansion (width : Nat) : layout width =
    (Binary.hash (gates width) (Vector.ofFn fun i => .wire i.val)
      (Vector.ofFn fun i => .wire (254 + i.val))).run #[] := rfl

attribute [local irreducible] layout

private theorem decode_output (ws : Array K) (w : Word W) (u : Word Bool)
    (rep : ∀ i : Fin 254, Represents ws w[i] u[i]) :
    bits (w.map (Compiler.Linear.value ws)) = u := by
  ext i hi
  have h := (rep ⟨i,hi⟩).now
  change w[i].value ws = (if u[i] then 1 else 0) at h
  simp only [bits, Vector.getElem_map]
  rw [h]
  cases u[i] <;> decide

private theorem result_correct (hashRule : HashRule) (input : Input K) (data : ProverData K)
    (h : Assumptions input data) :
    toNat (Netlist.result (layout 508).2.toList (layout 508).1 input) =
      ZkGolfPoseidon.hash (toNat input.x) (toNat input.y) := by
  let xs := (toElements input).toArray
  have hxs : xs = input.x.toArray ++ input.y.toArray := rfl
  have hsize : xs.size = 508 := by simp [hxs, scalarBits]
  let a : Word W := .ofFn fun i => .wire i.val
  let b : Word W := .ofFn fun i => .wire (254 + i.val)
  have ha (i : Fin 254) : Represents xs a[i] (bits input.x)[i] := by
    have hi : i.val < xs.size := by omega
    have he := representedWire (xs := xs) hi
    simpa [a, bits, hxs, Array.getElem_append, i.isLt] using he
  have hb (i : Fin 254) : Represents xs b[i] (bits input.y)[i] := by
    have hi : 254 + i.val < xs.size := by omega
    have he := representedWire (xs := xs) hi
    simpa [b, bits, hxs, Array.getElem_append, scalarBits] using he
  have hrun := hashRule (xs := xs) (t := xs) ha hb #[] (Later.refl xs)
  have hrep := hrun.holds
  change ∀ i : Fin 254, Represents (values xs ((Binary.hash (gates xs.size) a b).run #[]).2)
    ((Binary.hash (gates xs.size) a b).run #[]).1[i] ((Binary.hash boolGates (bits input.x) (bits input.y)).run)[i] at hrep
  dsimp only [a,b] at hrep
  rw [← layout_expansion] at hrep
  rw [hsize] at hrep
  let out := Netlist.result (layout 508).2.toList (layout 508).1 input
  let trueOut := (Binary.hash boolGates (bits input.x) (bits input.y)).run
  have hout : bits out = trueOut := decode_output _ _ _ hrep
  have hspec := hash_bool_correct (bits input.x) (bits input.y) (by rw [value_bits]; exact h.1)
    (by rw [value_bits]; exact h.2)
  change toNat out = _
  rw [← value_bits out, hout]
  simpa only [value_bits] using hspec

private theorem lift_result (gs : List (Compiler.Gate K)) (digest : Word W)
    (href : ∀ i d, Assumptions i d → toNat (Netlist.result gs digest i) =
      ZkGolfPoseidon.hash (toNat i.x) (toNat i.y)) :
    GeneralFormalCircuit.Soundness K (Netlist.circuit gs digest) Assumptions Spec := by
  intro n env vars input hi ha hh
  obtain ⟨out, req⟩ := Netlist.sound gs digest n env vars input hi ha hh
  refine ⟨?_, req⟩
  unfold Spec
  rw [out]
  let v := Netlist.result gs digest input
  have hv : toElements (Output.mk v) = v := rfl
  have hd := ProvableType.fromElements_toElements (Output.mk v)
  rw [hv] at hd
  change toNat (fromElements (M := Output) v).digest = _
  rw [hd]
  exact href input _ ha

/-- Correctness at the challenge boundary follows from the word simulation and
the netlist compiler. This theorem also checks the order of both input buses. -/
theorem circuitSoundness (hashRule : HashRule) :
    GeneralFormalCircuit.Soundness K (Netlist.circuit (layout 508).2.toList (layout 508).1)
      Assumptions Spec :=
  lift_result _ _ (result_correct hashRule)

end Solution.PoseidonBN254GF2
