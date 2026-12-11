import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontMul
import Challenge.Specs.BabyJubJub
import Mathlib.FieldTheory.Finite.Basic

/-! Division in `ZMod q` on CompPoly's Montgomery limbs (`MontDefs`): Fermat's `d ^ (q - 2)`
by square and multiply in the Montgomery domain, on top of the vendored `mul_spec`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381
namespace MontFermat

open Montgomery.Native64x8

/-- Square and multiply from the most significant bit: every bit squares `acc`, and a set
bit multiplies by `x` as well. -/
def powBits (q : Limbs8) (negInv : UInt64) (x : Limbs8) (bits : List Bool) (acc : Limbs8) :
    Limbs8 :=
  bits.foldl (fun acc b =>
    let sq := mul q negInv acc acc
    if b then mul q negInv sq x else sq) acc

/-- The BN254 scalar prime, BabyJubJub's base field, as limbs. -/
def qLimbs : Limbs8 := Limbs8.ofNat Specs.BabyJubJub.q

/-- `-q⁻¹ mod 2 ^ 32`. -/
def qNegInv : UInt64 := 0xefffffff

/-- `R ^ 2 mod q` with `R = 2 ^ 256`: a product with it puts a value in Montgomery form. -/
def r2Limbs : Limbs8 := Limbs8.ofNat (2 ^ 512 % Specs.BabyJubJub.q)

/-- Bits 252 down to 0 of `q - 2`. Its top bit, 253, is the accumulator's starting value. -/
def fermatBits : List Bool := (List.range 253).reverse.map (Specs.BabyJubJub.q - 2).testBit

/-- `n / d` in `ZMod q`, zero when `d` is: `d` into Montgomery form by a product with
`R ^ 2`, Fermat's inverse there, and out by the product with `n`, whose `R⁻¹` cancels the
inverse's `R`. Any 256-bit `n` and `d` are fine; neither needs to be reduced. -/
def quotientLimbs (n d : Limbs8) : Limbs8 :=
  let dM := mul qLimbs qNegInv r2Limbs d
  mul qLimbs qNegInv (powBits qLimbs qNegInv dM fermatBits dM) n

open Specs.BabyJubJub (q Fq)

/-- The value `x` stands for in Montgomery form, `x / 2 ^ 256` in `ZMod q`. -/
private def rep (x : Limbs8) : Fq := (x.toNat : Fq) * ((2 : Fq) ^ 256)⁻¹

private theorem q_lt : q < 2 ^ 256 := by norm_num

private theorem qLimbs_toNat : qLimbs.toNat = q := by
  rw [qLimbs, Limbs8.ofNat_toNat, Nat.mod_eq_of_lt q_lt]

private theorem two_pow_ne_zero : (2 : Fq) ^ 256 ≠ 0 := by
  refine pow_ne_zero _ fun h => ?_
  have h2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd two_pos h2) (by norm_num)

/-- `mul_spec` at the BabyJubJub constants, on represented values. -/
private theorem mul_rep (a b : Limbs8) (ha : a.Bounded) (hb : b.Bounded) (haq : a.toNat < q) :
    (mul qLimbs qNegInv a b).Bounded ∧ (mul qLimbs qNegInv a b).toNat < q ∧
      rep (mul qLimbs qNegInv a b) = rep a * rep b := by
  obtain ⟨hB, hlt, hmod⟩ := mul_spec qLimbs qNegInv a b (Limbs8.ofNat_bounded _) ha hb
    (by decide) (by rw [qLimbs_toNat]; decide) (qLimbs_toNat ▸ haq)
    (by rw [qLimbs_toNat]; norm_num)
  rw [qLimbs_toNat] at hlt hmod
  refine ⟨hB, hlt, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hR := two_pow_ne_zero
  simp only [rep]
  generalize (2 : Fq) ^ 256 = R at h hR ⊢
  rw [mul_mul_mul_comm, ← h, mul_comm R, mul_assoc, mul_inv_cancel_left₀ hR]

/-- The product with `R ^ 2` puts `d` into Montgomery form. -/
private theorem mul_r2Limbs (d : Limbs8) (hd : d.Bounded) :
    (mul qLimbs qNegInv r2Limbs d).Bounded ∧ (mul qLimbs qNegInv r2Limbs d).toNat < q ∧
      rep (mul qLimbs qNegInv r2Limbs d) = d.toNat := by
  have hmod : 2 ^ 512 % q < q := Nat.mod_lt _ (by norm_num)
  have hr : r2Limbs.toNat = 2 ^ 512 % q := by
    rw [r2Limbs, Limbs8.ofNat_toNat, Nat.mod_eq_of_lt (hmod.trans q_lt)]
  obtain ⟨hB, hlt, hrep⟩ := mul_rep r2Limbs d (Limbs8.ofNat_bounded _) hd (hr ▸ hmod)
  refine ⟨hB, hlt, ?_⟩
  have hR := two_pow_ne_zero
  rw [hrep, rep, rep, hr, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat,
    show 512 = 256 + 256 from rfl, pow_add, mul_inv_cancel_right₀ hR, mul_comm (d.toNat : Fq),
    mul_inv_cancel_left₀ hR]

/-- One step of `powBits`. Unifying that step after `cases b` unfolds the whole CIOS chain of
`mul`; with `b` unknown, `rfl` does not. -/
private theorem powBits_cons (x : Limbs8) (b : Bool) (bits : List Bool) (acc : Limbs8) :
    powBits qLimbs qNegInv x (b :: bits) acc =
      powBits qLimbs qNegInv x bits
        (if b then mul qLimbs qNegInv (mul qLimbs qNegInv acc acc) x
          else mul qLimbs qNegInv acc acc) := rfl

/-- Square and multiply on represented values: each bit takes the exponent `e` to
`2 * e + b`. -/
private theorem powBits_rep (x : Limbs8) (hx : x.Bounded) (bits : List Bool) (acc : Limbs8)
    (e : ℕ) (hb : acc.Bounded) (hlt : acc.toNat < q) (hrep : rep acc = rep x ^ e) :
    (powBits qLimbs qNegInv x bits acc).Bounded ∧ (powBits qLimbs qNegInv x bits acc).toNat < q ∧
      rep (powBits qLimbs qNegInv x bits acc)
        = rep x ^ bits.foldl (fun e b => 2 * e + b.toNat) e := by
  induction bits generalizing acc e with
  | nil => exact ⟨hb, hlt, hrep⟩
  | cons b bits ih =>
    obtain ⟨sb, slt, srep⟩ := mul_rep acc acc hb hb hlt
    obtain ⟨tb, tlt, trep⟩ := mul_rep _ x sb hx slt
    have hsq : rep (mul qLimbs qNegInv acc acc) = rep x ^ (2 * e) := by
      rw [srep, hrep, two_mul, pow_add]
    rw [powBits_cons, List.foldl_cons]
    cases b
    · rw [if_neg Bool.false_ne_true]
      exact ih _ (2 * e) sb slt hsq
    · rw [if_pos rfl]
      exact ih _ (2 * e + 1) tb tlt (by rw [trep, hsq, pow_succ])

/-- Reading the low `n` bits of `N` from the top, starting from `N >>> n`, rebuilds `N`. -/
private theorem foldl_testBit (N n : ℕ) :
    ((List.range n).reverse.map N.testBit).foldl (fun e b => 2 * e + b.toNat) (N >>> n) = N := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : 2 * (N >>> (n + 1)) + (N.testBit n).toNat = N >>> n := by
      rw [Nat.shiftRight_succ, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]
      omega
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.foldl_cons, step]
    exact ih

private theorem fermatBits_exp : fermatBits.foldl (fun e b => 2 * e + b.toNat) 1 = q - 2 := by
  have h := foldl_testBit (q - 2) 253
  rwa [show (q - 2) >>> 253 = 1 by decide] at h

/-- Fermat's little theorem; it holds at `0` too because `0⁻¹ = 0`. -/
private theorem pow_q_sub_two (y : Fq) : y ^ (q - 2) = y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, zero_pow (by norm_num), inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show q - 2 + 1 = q - 1 by norm_num]
    exact ZMod.pow_card_sub_one_eq_one hy

theorem quotientLimbs_spec (n d : Limbs8) (hn : n.Bounded) (hd : d.Bounded) :
    (quotientLimbs n d).Bounded ∧
      (quotientLimbs n d).toNat = ((n.toNat : Fq) * (d.toNat : Fq)⁻¹).val := by
  obtain ⟨db, dlt, drep⟩ := mul_r2Limbs d hd
  obtain ⟨pb, plt, prep⟩ := powBits_rep _ db fermatBits _ 1 db dlt (pow_one _).symm
  rw [fermatBits_exp, drep, pow_q_sub_two] at prep
  obtain ⟨rb, rlt, rrep⟩ := mul_rep _ n pb hn plt
  have key : rep (quotientLimbs n d) = (d.toNat : Fq)⁻¹ * rep n := by rw [← prep]; exact rrep
  have hval : ((quotientLimbs n d).toNat : Fq) = n.toNat * (d.toNat : Fq)⁻¹ := by
    refine mul_right_cancel₀ (inv_ne_zero two_pow_ne_zero) ?_
    simp only [rep] at key
    rw [key]
    ring
  exact ⟨rb, by rw [← hval]; exact (ZMod.val_cast_of_lt rlt).symm⟩

end MontFermat
end Solution.BabyJubJubScalarMulFixedBaseBLS12381
