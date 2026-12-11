import Challenge.Specs.BLS12381Fr
import Challenge.Specs.BabyJubJub
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MulMod

/-! The BLS12-381 host field and the two representations of a BN254 scalar inside it:
one packed wire, or four 64-bit limbs. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Specs.BLS12381Fr

abbrev Host := F scalarPrime
abbrev Wire := Expression Host
abbrev Word := Vector Wire 4

/-- The emulated modulus, the BN254 scalar prime. -/
abbrev q : ℕ := Specs.BabyJubJub.q

instance : Fact (scalarPrime > 2) := ⟨by decide⟩

def params : BigIntParams scalarPrime 4 where
  B := 64
  W := 69
  hB := by decide
  hW := by decide
  hB1 := by decide
  hWB := by decide
  hWp := by decide
  hp := by decide

theorem q_lt : q < 2 ^ 254 := by decide
theorem width_lt : 2 ^ 254 < scalarPrime := by decide
theorem two_q_lt : 2 * q < scalarPrime := by decide
theorem width_q_lt : 2 ^ 254 + q < scalarPrime := by decide

def constWire (n : Nat) : Wire := .const (n : Host)

def constWord (n : Nat) : Word :=
  Vector.ofFn fun k => constWire (n / 2 ^ (64 * k.val) % 2 ^ 64)

/-- Recombining limbs is linear, so packing costs nothing. -/
def pack (x : Word) : Wire :=
  Fin.foldl 4 (fun sum k => sum + constWire (2 ^ (64 * k.val)) * x[k]) 0

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
