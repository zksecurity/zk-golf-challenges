import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
# BabyJubJub scalar multiplication

BabyJubJub is the twisted Edwards curve `a·x² + y² = 1 + d·x²·y²` over the BN254 scalar
field, with `a = 168700` and `d = 168696` (EIP-2494). `add` is circomlib's `BabyAdd`.
Because `a` is a square and `d` is not, neither denominator vanishes on the curve, so the
law is complete there and `(0, 1)` is its neutral element.

`mul k P` doubles and adds from bit 253 of `k` down to bit 0. It computes `[k]P` for every
scalar below `2^254`, which covers every BN254 scalar.
-/

namespace Specs.BabyJubJub

/-- The BN254 scalar-field modulus. -/
abbrev q : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-! Pratt certificates for the factors of `q - 1` above a million. -/

private theorem p639533339 : Nat.Prime 639533339 := by
  apply lucas_primality 639533339 (2 : ZMod 639533339)
  · reduce_mod_char
  intro r hr hd
  have hfac : 639533339 - 1 = 2 * 229 * 853 * 1637 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p405928799 : Nat.Prime 405928799 := by
  apply lucas_primality 405928799 (22 : ZMod 405928799)
  · reduce_mod_char
  intro r hr hd
  have hfac : 405928799 - 1 = 2 * 11 * 3691 * 4999 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p12048837557 : Nat.Prime 12048837557 := by
  apply lucas_primality 12048837557 (2 : ZMod 12048837557)
  · reduce_mod_char
  intro r hr hd
  have hfac : 12048837557 - 1 = 2 ^ 2 * 7 ^ 2 * 661 * 93001 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p5156902474397 : Nat.Prime 5156902474397 := by
  apply lucas_primality 5156902474397 (2 : ZMod 5156902474397)
  · reduce_mod_char
  intro r hr hd
  have hfac : 5156902474397 - 1 = 2 ^ 2 * 107 * 12048837557 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p12048837557
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p1670836401704629 : Nat.Prime 1670836401704629 := by
  apply lucas_primality 1670836401704629 (2 : ZMod 1670836401704629)
  · reduce_mod_char
  intro r hr hd
  have hfac : 1670836401704629 - 1 = 2 ^ 2 * 3 ^ 4 * 5156902474397 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p5156902474397
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p65865678001877903 : Nat.Prime 65865678001877903 := by
  apply lucas_primality 65865678001877903 (5 : ZMod 65865678001877903)
  · reduce_mod_char
  intro r hr hd
  have hfac : 65865678001877903 - 1 = 2 * 83 * 379 * 1637 * 639533339 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p639533339
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p13818364434197438864469338081 : Nat.Prime 13818364434197438864469338081 := by
  apply lucas_primality 13818364434197438864469338081 (3 : ZMod 13818364434197438864469338081)
  · reduce_mod_char
  intro r hr hd
  have hfac : 13818364434197438864469338081 - 1 =
      2 ^ 5 * 5 * 823 * 1593227 * 65865678001877903 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p65865678001877903
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

/-- Lucas's test with witness 5, nested for the large factors of `q - 1`. -/
theorem q_prime : Nat.Prime q := by
  apply lucas_primality q (5 : ZMod q)
  · unfold q
    reduce_mod_char
  intro r hr hd
  have hfac : q - 1 = 2 ^ 28 * 3 ^ 2 * 13 * 29 * 983 * 11003 * 237073 * 405928799 *
      1670836401704629 * 13818364434197438864469338081 := by
    unfold q; norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p405928799
        | exact p1670836401704629
        | exact p13818364434197438864469338081
        | norm_num)).mp hd
    subst r
    unfold q
    reduce_mod_char
    decide

instance : Fact (Nat.Prime q) := ⟨q_prime⟩

abbrev Fq : Type := ZMod q

def a : Fq := 168700
def d : Fq := 168696

structure Point where
  x : Fq
  y : Fq
deriving DecidableEq

def OnCurve (P : Point) : Prop :=
  a * P.x ^ 2 + P.y ^ 2 = 1 + d * P.x ^ 2 * P.y ^ 2

instance (P : Point) : Decidable (OnCurve P) := by
  unfold OnCurve
  infer_instance

def zero : Point := ⟨0, 1⟩

/-- `ZMod`'s inverse sends zero to zero, but no denominator is zero on the curve. -/
def add (P Q : Point) : Point :=
  let t := d * P.x * Q.x * P.y * Q.y
  ⟨(P.x * Q.y + P.y * Q.x) * (1 + t)⁻¹, (P.y * Q.y - a * P.x * Q.x) * (1 - t)⁻¹⟩

abbrev scalarBits : ℕ := 254

/-- Double the accumulator, then add `P` when bit `i` of `k` is set. -/
def step (k : ℕ) (P acc : Point) (i : ℕ) : Point :=
  let doubled := add acc acc
  if k.testBit i then add doubled P else doubled

def mul (k : ℕ) (P : Point) : Point :=
  (List.range scalarBits).reverse.foldl (step k P) zero

/-- circomlib's `Base8`, eight times the curve generator. -/
def base8 : Point :=
  ⟨5299619240641551281634865583518297030282874472190772894086521144482721001553,
   16950150798460657717958625567821834550301663161624707787222815936182638968203⟩

/-- The prime order of `base8`. The full curve group has order `8 * order`. -/
abbrev order : ℕ :=
  2736030358979909402780800718157159386076813972158567259200215660948447373041

-- Known answers from circomlibjs v0.1.7's test/babyjub.js. Its `mulPointEscalar` adds from
-- the least significant bit, so agreeing with it also exercises the group law.
private def p1 : Point :=
  ⟨17777552123799933955779906779655732241715742912184938656739573121738514868268,
   2626589144620713026669568689430873010625803728049924121243784502389097019475⟩

private def p2 : Point :=
  ⟨16540640123574156134436876038791482806971768689494387082833631921987005038935,
   20819045374670962167435360035096875258406992893633759881276124905556507972311⟩

#guard add zero zero == zero
#guard decide (OnCurve p1) && decide (OnCurve p2) && decide (OnCurve base8)
#guard add p1 p1 ==
  ⟨6890855772600357754907169075114257697580319025794532037257385534741338397365,
   4338620300185947561074059802482547481416142213883829469920100239455078257889⟩
#guard add p1 p2 ==
  ⟨7916061937171219682591368294088513039687205273691143098332585753343424131937,
   14035240266687799601661095864649209771790948434046947201833777492504781204499⟩
#guard mul 3 p1 ==
  ⟨19372461775513343691590086534037741906533799473648040012278229434133483800898,
   9458658722007214007257525444427903161243386465067105737478306991484593958249⟩
#guard mul 14035240266687799601661095864649209771790948434046947201833777492504781204499 p1 ==
  ⟨17070357974431721403481313912716834497662307308519659060910483826664480189605,
   4014745322800118607127020275658861516666525056516280575712425373174125159339⟩
#guard mul 20819045374670962167435360035096875258406992893633759881276124905556507972311
    (add p1 p1) ==
  ⟨13563888653650925984868671744672725781658357821216877865297235725727006259983,
   8442587202676550862664528699803615547505326611544120184665036919364004251662⟩

-- `base8` has prime order `order`. The largest scalars set bit 253; their answers were
-- computed with least-significant-bit-first double-and-add.
#guard mul order base8 == zero
#guard mul (2 ^ scalarBits - 1) base8 ==
  ⟨21867181399781016431788853752631897451535868481996868905060457433454580573033,
   10430189679455293670344398787914326694576604686992256148960199649036580432655⟩
#guard mul (2 ^ scalarBits - 1) p1 ==
  ⟨7414062243079878588790661048305780388701991825863665228373889620585114944564,
   7924783677270839779870759884484975373347959420170929611596127200861092255424⟩

end Specs.BabyJubJub
