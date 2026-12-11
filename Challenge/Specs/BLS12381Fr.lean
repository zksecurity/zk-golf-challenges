import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-! # The BLS12-381 scalar field

The BLS12-381 challenge circuits are rank-one constraint systems over this field.
-/

namespace Specs.BLS12381Fr

/-- Order of the prime-order subgroup of BLS12-381. -/
abbrev scalarPrime : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-! Pratt certificates for the factors of `scalarPrime - 1` above a million. -/

private theorem p2508409 : Nat.Prime 2508409 := by
  apply lucas_primality 2508409 (11 : ZMod 2508409)
  · reduce_mod_char
  intro r hr hd
  have hfac : 2508409 - 1 = 2 ^ 3 * 3 ^ 4 * 7 ^ 2 * 79 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p2529403 : Nat.Prime 2529403 := by
  apply lucas_primality 2529403 (2 : ZMod 2529403)
  · reduce_mod_char
  intro r hr hd
  have hfac : 2529403 - 1 = 2 * 3 * 23 * 18329 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p52437899 : Nat.Prime 52437899 := by
  apply lucas_primality 52437899 (2 : ZMod 52437899)
  · reduce_mod_char
  intro r hr hd
  have hfac : 52437899 - 1 = 2 * 43 * 609743 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p2653753 : Nat.Prime 2653753 := by
  apply lucas_primality 2653753 (5 : ZMod 2653753)
  · reduce_mod_char
  intro r hr hd
  have hfac : 2653753 - 1 = 2 ^ 3 * 3 * 110573 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p63690073 : Nat.Prime 63690073 := by
  apply lucas_primality 63690073 (7 : ZMod 63690073)
  · reduce_mod_char
  intro r hr hd
  have hfac : 63690073 - 1 = 2 ^ 3 * 3 * 2653753 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p2653753
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p254760293 : Nat.Prime 254760293 := by
  apply lucas_primality 254760293 (2 : ZMod 254760293)
  · reduce_mod_char
  intro r hr hd
  have hfac : 254760293 - 1 = 2 ^ 2 * 63690073 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p63690073
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

/-- The element 7 has order `scalarPrime - 1`; Lucas certificates cover its large factors. -/
theorem scalarPrime_prime : Nat.Prime scalarPrime := by
  apply lucas_primality scalarPrime (7 : ZMod scalarPrime)
  · unfold scalarPrime
    reduce_mod_char
  intro r hr hd
  have hfac : scalarPrime - 1 =
      2 ^ 32 * 3 * 11 * 19 * 10177 * 125527 * 859267 * 906349 ^ 2 *
      2508409 * 2529403 * 52437899 * 254760293 ^ 2 := by
    unfold scalarPrime; norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p2508409
        | exact p2529403
        | exact p52437899
        | exact p254760293
        | norm_num)).mp hd
    subst r
    unfold scalarPrime
    reduce_mod_char
    decide

instance : Fact scalarPrime.Prime := ⟨scalarPrime_prime⟩

end Specs.BLS12381Fr
