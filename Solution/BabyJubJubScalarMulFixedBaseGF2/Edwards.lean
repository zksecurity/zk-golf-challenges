import Challenge.Specs.BabyJubJub
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Twisted Edwards facts for BabyJubJub

The circuit keeps its accumulator in projective coordinates `(X : Y : Z)` and inverts once at
the end. Only within a step does it use extended coordinates (Hisil, Wong, Carter and Dawson,
2008): the doubling also returns `T`, which the mixed addition consumes. Soundness rests on
three facts: the affine law never divides by zero on the curve, it keeps points on the curve,
and the extended formulas represent it.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Edwards

open Specs.BabyJubJub

/-- Quadratic reciprocity decides this without a 254-bit modular power. -/
theorem d_not_square : ¬IsSquare d := by
  have h : legendreSym q (168696 : ℕ) = -1 := by norm_num
  rw [legendreSym.eq_neg_one_iff'] at h
  unfold d
  exact_mod_cast h

private def sqrtA : Fq :=
  7214280148105020021932206872019688659210616427216992810330019057549499971851

private theorem sqrtA_sq : sqrtA ^ 2 = a := by
  unfold sqrtA a Fq q
  reduce_mod_char

/-- Bernstein–Lange: `d·x₁x₂y₁y₂ = ε = ±1` makes `d` a square unless `s·x₂ + y₂ = 0`. -/
private theorem sq_identity {s ε x₁ y₁ x₂ y₂ : Fq} (hs : s ^ 2 = a) (hε : ε ^ 2 = 1)
    (h₁ : a * x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2)
    (h₂ : a * x₂ ^ 2 + y₂ ^ 2 = 1 + d * x₂ ^ 2 * y₂ ^ 2) (ht : d * x₁ * x₂ * y₁ * y₂ = ε) :
    (s * x₁ + ε * y₁) ^ 2 = d * (x₁ * y₁ * (s * x₂ + y₂)) ^ 2 := by
  linear_combination (x₁ ^ 2 - d * x₁ ^ 2 * y₁ ^ 2 * x₂ ^ 2) * hs + (y₁ ^ 2 - 1) * hε
    - (2 * s * x₁ * y₁ + d * x₁ * x₂ * y₁ * y₂ + ε) * ht - d * x₁ ^ 2 * y₁ ^ 2 * h₂ + h₁

private theorem t_ne {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) {ε : Fq} (hε : ε ^ 2 = 1) :
    d * P.x * Q.x * P.y * Q.y ≠ ε := by
  obtain ⟨x₁, y₁⟩ := P
  obtain ⟨x₂, y₂⟩ := Q
  unfold OnCurve at hP hQ
  dsimp only at hP hQ ⊢
  intro ht
  have h0 : d * x₁ * x₂ * y₁ * y₂ ≠ 0 := by
    rw [ht]
    rintro rfl
    norm_num at hε
  simp only [ne_eq, mul_eq_zero, not_or] at h0
  obtain ⟨⟨⟨⟨-, hx₁⟩, -⟩, hy₁⟩, hy₂⟩ := h0
  have key : ∀ s : Fq, s ^ 2 = a → s * x₂ + y₂ ≠ 0 → False := by
    intro s hs hne
    apply d_not_square
    refine ⟨(s * x₁ + ε * y₁) / (x₁ * y₁ * (s * x₂ + y₂)), ?_⟩
    have hden : x₁ * y₁ * (s * x₂ + y₂) ≠ 0 := mul_ne_zero (mul_ne_zero hx₁ hy₁) hne
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden hden)]
    linear_combination -sq_identity hs hε hP hQ ht
  -- `s·x₂ + y₂` and `-s·x₂ + y₂` cannot both vanish: their sum is `2·y₂ ≠ 0`.
  by_cases h : sqrtA * x₂ + y₂ = 0
  · refine key (-sqrtA) (by rw [neg_sq]; exact sqrtA_sq) fun h' => hy₂ ?_
    have h2 : (2 : Fq) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; norm_num)
    have : (2 : Fq) * y₂ = 0 := by linear_combination h + h'
    exact (mul_eq_zero.mp this).resolve_left h2
  · exact key sqrtA sqrtA_sq h

/-- On the curve, `d·x₁x₂y₁y₂ ≠ ±1` because `a` is a square and `d` is not. -/
theorem denominators_ne_zero {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    1 + d * P.x * Q.x * P.y * Q.y ≠ 0 ∧ 1 - d * P.x * Q.x * P.y * Q.y ≠ 0 :=
  ⟨fun h => t_ne hP hQ (ε := -1) (by norm_num) (by linear_combination h),
   fun h => t_ne hP hQ (ε := 1) (by norm_num) (by linear_combination -h)⟩

/-- The closure identity with denominators cleared. The multipliers come from writing it as a
polynomial in `a·xᵢ² + yᵢ²` and `d·xᵢ²yᵢ²`, where it vanishes once each is replaced by its
value on the curve. -/
private theorem add_onCurve_cleared {x₁ y₁ x₂ y₂ : Fq}
    (h₁ : a * x₁ ^ 2 + y₁ ^ 2 = 1 + d * x₁ ^ 2 * y₁ ^ 2)
    (h₂ : a * x₂ ^ 2 + y₂ ^ 2 = 1 + d * x₂ ^ 2 * y₂ ^ 2) :
    a * (x₁ * y₂ + y₁ * x₂) ^ 2 * (1 - d * x₁ * x₂ * y₁ * y₂) ^ 2
        + (y₁ * y₂ - a * x₁ * x₂) ^ 2 * (1 + d * x₁ * x₂ * y₁ * y₂) ^ 2
      = (1 + d * x₁ * x₂ * y₁ * y₂) ^ 2 * (1 - d * x₁ * x₂ * y₁ * y₂) ^ 2
        + d * (x₁ * y₂ + y₁ * x₂) ^ 2 * (y₁ * y₂ - a * x₁ * x₂) ^ 2 := by
  linear_combination
    ((1 + d * x₁ ^ 2 * y₁ ^ 2 * d * x₂ ^ 2 * y₂ ^ 2) * (a * x₂ ^ 2 + y₂ ^ 2)
      - d * x₂ ^ 2 * y₂ ^ 2 * (a * x₁ ^ 2 + y₁ ^ 2 + 1 + d * x₁ ^ 2 * y₁ ^ 2)) * h₁
    + ((1 + d * x₁ ^ 2 * y₁ ^ 2 * d * x₂ ^ 2 * y₂ ^ 2) * (1 + d * x₁ ^ 2 * y₁ ^ 2)
      - d * x₁ ^ 2 * y₁ ^ 2 * (a * x₂ ^ 2 + y₂ ^ 2 + 1 + d * x₂ ^ 2 * y₂ ^ 2)) * h₂

private theorem onCurve_of_cleared {N₁ N₂ D₁ D₂ : Fq} (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0)
    (h : a * N₁ ^ 2 * D₂ ^ 2 + N₂ ^ 2 * D₁ ^ 2 = D₁ ^ 2 * D₂ ^ 2 + d * N₁ ^ 2 * N₂ ^ 2) :
    OnCurve ⟨N₁ * D₁⁻¹, N₂ * D₂⁻¹⟩ := by
  unfold OnCurve
  dsimp only
  field_simp
  linear_combination h

theorem add_onCurve {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨h₁, h₂⟩ := denominators_ne_zero hP hQ
  exact onCurve_of_cleared h₁ h₂ (add_onCurve_cleared hP hQ)

theorem zero_onCurve : OnCurve zero := by
  simp [OnCurve, zero]

theorem base8_onCurve : OnCurve base8 := by
  unfold OnCurve base8 a d Fq q
  dsimp only
  reduce_mod_char

/-- A point in extended coordinates `(X : Y : Z : T)`. -/
structure Ext where
  X : Fq
  Y : Fq
  Z : Fq
  T : Fq

/-- `E` represents the affine point `(X/Z, Y/Z)`, and `T = X·Y/Z`. -/
def Represents (E : Ext) (P : Point) : Prop :=
  E.Z ≠ 0 ∧ E.X = P.x * E.Z ∧ E.Y = P.y * E.Z ∧ E.T = P.x * P.y * E.Z

/-- Unified addition `add-2008-hwcd`, which also doubles. -/
def extAdd (E₁ E₂ : Ext) : Ext :=
  let A := E₁.X * E₂.X
  let B := E₁.Y * E₂.Y
  let C := d * E₁.T * E₂.T
  let D := E₁.Z * E₂.Z
  let E := (E₁.X + E₁.Y) * (E₂.X + E₂.Y) - A - B
  let F := D - C
  let G := D + C
  let H := B - a * A
  ⟨E * F, G * H, F * G, E * H⟩

/-- Dedicated doubling `dbl-2008-hwcd`. It ignores `T` and uses the curve equation instead. -/
def extDouble (E₁ : Ext) : Ext :=
  let A := E₁.X * E₁.X
  let B := E₁.Y * E₁.Y
  let C := 2 * (E₁.Z * E₁.Z)
  let D := a * A
  let E := (E₁.X + E₁.Y) * (E₁.X + E₁.Y) - A - B
  let G := D + B
  let F := G - C
  let H := D - B
  ⟨E * F, G * H, F * G, E * H⟩

/-- Both formulas output `(E·F, G·H, F·G, E·H)` with `E/G` and `H/F` the affine coordinates. -/
private theorem represents_of {E : Ext} {N₁ N₂ D₁ D₂ k₁ k₂ : Fq} (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hX : E.X = N₁ * k₁ * (D₂ * k₂))
    (hY : E.Y = D₁ * k₁ * (N₂ * k₂)) (hZ : E.Z = D₂ * k₂ * (D₁ * k₁))
    (hT : E.T = N₁ * k₁ * (N₂ * k₂)) :
    Represents E ⟨N₁ * D₁⁻¹, N₂ * D₂⁻¹⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hZ]
    exact mul_ne_zero (mul_ne_zero hD₂ hk₂) (mul_ne_zero hD₁ hk₁)
  · dsimp only
    rw [hX, hZ]
    field_simp
  · dsimp only
    rw [hY, hZ]
    field_simp
  · dsimp only
    rw [hT, hZ]
    field_simp

theorem extAdd_represents {E₁ E₂ : Ext} {P Q : Point}
    (h₁ : Represents E₁ P) (h₂ : Represents E₂ Q) (hP : OnCurve P) (hQ : OnCurve Q) :
    Represents (extAdd E₁ E₂) (add P Q) := by
  obtain ⟨hD₁, hD₂⟩ := denominators_ne_zero hP hQ
  obtain ⟨hZ₁, hX₁, hY₁, hT₁⟩ := h₁
  obtain ⟨hZ₂, hX₂, hY₂, hT₂⟩ := h₂
  have hk := mul_ne_zero hZ₁ hZ₂
  refine represents_of hD₁ hD₂ hk hk ?_ ?_ ?_ ?_ <;>
    simp only [extAdd, hX₁, hY₁, hT₁, hX₂, hY₂, hT₂] <;> ring

theorem extDouble_represents {E₁ : Ext} {P : Point} (h : Represents E₁ P) (hP : OnCurve P) :
    Represents (extDouble E₁) (add P P) := by
  obtain ⟨hD₁, hD₂⟩ := denominators_ne_zero hP hP
  obtain ⟨hZ, hX, hY, -⟩ := h
  have hk : E₁.Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  unfold OnCurve at hP
  -- `G` and `-F` equal `(1 ± d·x²y²)·Z²` only modulo the curve equation.
  refine represents_of (k₁ := E₁.Z ^ 2) (k₂ := -E₁.Z ^ 2) hD₁ hD₂ hk (neg_ne_zero.mpr hk)
    ?_ ?_ ?_ ?_ <;> simp only [extDouble, hX, hY]
  · linear_combination 2 * P.x * P.y * E₁.Z ^ 4 * hP
  · linear_combination (a * P.x ^ 2 - P.y ^ 2) * E₁.Z ^ 4 * hP
  · linear_combination
      (a * P.x ^ 2 + P.y ^ 2 - 1 + d * P.x ^ 2 * P.y ^ 2) * E₁.Z ^ 4 * hP
  · ring

/-- Every affine point is represented with `Z = 1`. -/
theorem represents_affine_point (P : Point) : Represents ⟨P.x, P.y, 1, P.x * P.y⟩ P :=
  ⟨one_ne_zero, (mul_one _).symm, (mul_one _).symm, (mul_one _).symm⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.Edwards
