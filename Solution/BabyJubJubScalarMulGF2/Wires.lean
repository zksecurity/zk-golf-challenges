import Solution.BabyJubJubScalarMulGF2.WordRefinement
import Solution.BabyJubJubScalarMulGF2.WordSemantics

/-! GF(2) wires read as Booleans: an input wire represents its own bit, and a represented
output word decodes to its Boolean word. -/

namespace Solution.BabyJubJubScalarMulGF2.Builder

open Challenge.F2Bits Binary

def readBit (a : K) : Bool := decide (a.val = 1)

theorem field_bit (a : K) : a = if readBit a then 1 else 0 := by
  have hi := ZMod.val_lt a
  change a.val < 2 at hi
  have h : a.val = 0 ∨ a.val = 1 := by omega
  have ha := (ZMod.natCast_zmod_val a).symm
  rcases h with h | h <;> simpa [readBit, h] using ha

theorem readBit_nat (a : K) : (readBit a).toNat = a.val := by
  have hi := ZMod.val_lt a
  change a.val < 2 at hi
  by_cases h : a.val = 1
  · simp [readBit, h]
  · have : a.val = 0 := by omega
    simp [readBit, this]

def bits (word : Vector K 254) : Word Bool := word.map readBit

theorem value_bits (w : Vector K 254) : value (bits w) = toNat w := by
  unfold value prefixValue toNat wordAt
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [wireAt_bool_get _ _ hi']
  simp [bits, bitAt, hi', readBit_nat, Nat.mul_comm]

/-- Scalar bits read from wires are the bits of the scalar's value. -/
theorem wireAt_bits (w : Vector K 254) (i : Nat) :
    wireAt boolGates (bits w) i = (toNat w).testBit i := by
  rw [← value_bits, value_testBit_all]

/-- A canonical input word is the encoding of its value. -/
theorem bits_enc (w : Vector K 254) (h : toNat w < Specs.BabyJubJub.q) :
    bits w = enc (toNat w : Fq) :=
  eq_enc (by rw [value_bits]; exact (ZMod.val_natCast_of_lt h).symm)

theorem representedWire {xs : Array K} {i : Nat} (hi : i < xs.size) :
    Represents xs (.wire i) (readBit xs[i]) := by
  intro more
  change ((xs ++ more)[i]?).getD 0 = if readBit xs[i] then 1 else 0
  simpa [Array.getElem?_append, hi] using field_bit xs[i]

theorem decode_output (ws : Array K) (w : Word W) (u : Word Bool)
    (rep : ∀ i : Fin 254, Represents ws w[i] u[i]) :
    bits (w.map (Compiler.Linear.value ws)) = u := by
  ext i hi
  have h := (rep ⟨i,hi⟩).now
  change w[i].value ws = (if u[i] then 1 else 0) at h
  simp only [bits, Vector.getElem_map]
  rw [h]
  cases u[i] <;> decide

/-- The value of a decoded output word that carries `x`. -/
theorem toNat_decode {ws : Array K} {w : Word W} {x : Fq} (h : WordRep ws w (enc x)) :
    toNat (w.map (Compiler.Linear.value ws)) = x.val := by
  rw [← value_bits, decode_output ws w _ h, value_enc]

end Solution.BabyJubJubScalarMulGF2.Builder
