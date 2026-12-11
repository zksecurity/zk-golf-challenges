import Solution.BabyJubJubScalarMulGF2.Ladder
import Solution.BabyJubJubScalarMulGF2.Edwards
import Mathlib.FieldTheory.Finite.Basic

/-! On field elements the algorithm computes `Specs.BabyJubJub.mul`. The loop keeps the
spec's accumulator in projective coordinates, so each step follows from the Edwards facts,
and one Fermat inversion returns to affine coordinates. -/

namespace Solution.BabyJubJubScalarMulGF2.Binary

open Edwards
open Specs.BabyJubJub (Point OnCurve)

def fieldOps : ScalarOps Id Bool Fq where
  literal k := (k : Fq)
  add x y := x + y
  sub x y := x - y
  mul x y := x * y
  mulConst k x := (k : Fq) * x
  double x := 2 * x
  select b x y := if b then x else y

/-- `P` represents `Q` with `Z ≠ 0`. The loop state carries no `T`. -/
def ProjRep (P : Proj Fq) (Q : Point) : Prop :=
  P.Z ≠ 0 ∧ P.X = Q.x * P.Z ∧ P.Y = Q.y * P.Z

def pointBase (P : Point) : BaseOps Id Fq where
  mulX s := s * P.x
  mulY s := s * P.y
  mulSum s := s * (P.x + P.y)
  mulDT s := s * (Specs.BabyJubJub.d * P.x * P.y)

def toExt (P : ExtPt Fq) : Ext := ⟨P.X, P.Y, P.Z, P.T⟩

theorem dbl_field (P : Proj Fq) (T : Fq) :
    toExt (dbl fieldOps P).run = extDouble ⟨P.X, P.Y, P.Z, T⟩ := rfl

theorem madd_field (P : Point) (D : ExtPt Fq) :
    (madd fieldOps (pointBase P) D).run =
      let E := extAdd (toExt D) ⟨P.x, P.y, 1, P.x * P.y⟩
      ⟨E.X, E.Y, E.Z⟩ := by
  have ha : ((coeffA : ℕ) : Fq) = Specs.BabyJubJub.a := rfl
  change Proj.mk _ _ _ = Proj.mk _ _ _
  dsimp only [fieldOps, pointBase]
  simp only [extAdd, toExt, ha, Proj.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem ladderStep_field (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q) (acc : Proj Fq)
    (h : ProjRep acc Q) (b : Bool) :
    let R := if b then Specs.BabyJubJub.add (Specs.BabyJubJub.add Q Q) P
      else Specs.BabyJubJub.add Q Q
    ProjRep (ladderStep fieldOps (pointBase P) b acc).run R ∧ OnCurve R := by
  have hrep : Represents ⟨acc.X, acc.Y, acc.Z, Q.x * Q.y * acc.Z⟩ Q :=
    ⟨h.1, h.2.1, h.2.2, rfl⟩
  let D := (dbl fieldOps acc).run
  have hD : Represents (toExt D) (Specs.BabyJubJub.add Q Q) := by
    rw [dbl_field acc (Q.x * Q.y * acc.Z)]
    exact extDouble_represents hrep hQ
  have hQQ := add_onCurve hQ hQ
  have hS := extAdd_represents hD (represents_affine_point P) hQQ hP
  have hrun : (ladderStep fieldOps (pointBase P) b acc).run =
      if b then (madd fieldOps (pointBase P) D).run else ⟨D.X, D.Y, D.Z⟩ := by
    cases b <;> rfl
  rw [hrun, madd_field]
  obtain ⟨hD₁, hD₂, hD₃, -⟩ := hD
  obtain ⟨hS₁, hS₂, hS₃, -⟩ := hS
  cases b
  · exact ⟨⟨hD₁, hD₂, hD₃⟩, hQQ⟩
  · exact ⟨⟨hS₁, hS₂, hS₃⟩, add_onCurve hQQ hP⟩

/-- The invariant of the main loop: the state represents the spec's accumulator, which
stays on the curve. -/
theorem ladder_field (P : Point) (hP : OnCurve P) (k : ℕ) :
    ∀ (is : List Nat) (acc : Proj Fq) (Q : Point), ProjRep acc Q → OnCurve Q →
      ProjRep (ladder fieldOps (pointBase P) (fun i => k.testBit i) is acc).run
        (is.foldl (Specs.BabyJubJub.step k P) Q) ∧
      OnCurve (is.foldl (Specs.BabyJubJub.step k P) Q)
  | [], _, _, h, hQ => ⟨h, hQ⟩
  | i :: is, acc, Q, h, hQ => by
    have hs := ladderStep_field P Q hP hQ acc h (k.testBit i)
    exact ladder_field P hP k is _ _ hs.1 hs.2

/-- The value of a most-significant-first bit list. -/
def msbValue : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + msbValue bs

theorem powChain_field (z : Fq) : ∀ (bs : List Bool) (acc : Fq),
    (powChain fieldOps z bs acc).run = acc ^ 2 ^ bs.length * z ^ msbValue bs
  | [], acc => by
    change acc = acc ^ 2 ^ 0 * z ^ 0
    simp
  | false :: bs, acc => by
    change (powChain fieldOps z bs (acc * acc)).run = _
    rw [powChain_field z bs]
    simp only [msbValue, List.length_cons, Bool.toNat_false, Nat.zero_mul, Nat.zero_add,
      pow_succ, pow_mul]
    ring
  | true :: bs, acc => by
    change (powChain fieldOps z bs (acc * acc * z)).run = _
    rw [powChain_field z bs]
    simp only [msbValue, List.length_cons, Bool.toNat_true, Nat.one_mul, pow_succ, pow_mul,
      pow_add]
    ring

theorem msbValue_testBit (N : ℕ) : ∀ n, msbValue ((List.range n).reverse.map N.testBit) = N % 2 ^ n
  | 0 => by simp [msbValue, Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, msbValue, msbValue_testBit N n, List.length_map, List.length_reverse,
      List.length_range, Nat.mod_pow_succ, Nat.add_comm]
    congr 1
    rw [Nat.mul_comm, Nat.testBit_eq_decide_div_mod_eq]
    have : N / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : N / 2 ^ n % 2 = 1 <;> simp_all

/-- `invBits` encodes the exponent `q - 2`. -/
theorem invBits_exponent : 2 ^ invBits.length + msbValue invBits = modulus - 2 := by
  rw [invBits, msbValue_testBit, List.length_map, List.length_reverse, List.length_range]
  decide

theorem mul_pow_inv {x z : Fq} (hz : z ≠ 0) : x * z * z ^ (modulus - 2) = x := by
  have h := ZMod.pow_card_sub_one_eq_one hz
  have hq : Specs.BabyJubJub.q - 1 = (modulus - 2) + 1 := by decide
  rw [hq, pow_succ] at h
  calc x * z * z ^ (modulus - 2) = x * (z ^ (modulus - 2) * z) := by ring
    _ = x := by rw [h, mul_one]

theorem affine_field (bs : List Bool) (hbs : 2 ^ bs.length + msbValue bs = modulus - 2)
    (P : Proj Fq) (Q : Point) (h : ProjRep P Q) :
    (affine fieldOps bs P).run = (Q.x, Q.y) := by
  have hz : (powChain fieldOps P.Z bs P.Z).run = P.Z ^ (modulus - 2) := by
    rw [powChain_field, ← pow_add, hbs]
  change (P.X * (powChain fieldOps P.Z bs P.Z).run, P.Y * (powChain fieldOps P.Z bs P.Z).run) = _
  obtain ⟨hz₀, hx, hy⟩ := h
  rw [hz, hx, hy, mul_pow_inv hz₀, mul_pow_inv hz₀]

theorem scalarMulWith_field (is : List Nat) (bs : List Bool)
    (hbs : 2 ^ bs.length + msbValue bs = modulus - 2) (P : Point) (hP : OnCurve P) (k : ℕ) :
    (scalarMulWith fieldOps is bs (pointBase P) (fun i => k.testBit i)).run =
      ((is.foldl (Specs.BabyJubJub.step k P) Specs.BabyJubJub.zero).x,
        (is.foldl (Specs.BabyJubJub.step k P) Specs.BabyJubJub.zero).y) := by
  have h₀ : ProjRep ⟨fieldOps.literal 0, fieldOps.literal 1, fieldOps.literal 1⟩
      Specs.BabyJubJub.zero := by
    simp [ProjRep, fieldOps, Specs.BabyJubJub.zero]
  exact affine_field bs hbs _ _ (ladder_field P hP k is _ _ h₀ zero_onCurve).1

theorem varBase_field (x y : Fq) :
    varBase fieldOps x y (x + y) ((coeffD : ℕ) * (x * y)) = pointBase ⟨x, y⟩ := by
  simp only [varBase, pointBase, fieldOps, BaseOps.mk.injEq, true_and]
  funext s
  change s * ((coeffD : ℕ) * (x * y)) = s * (Specs.BabyJubJub.d * x * y)
  rw [show ((coeffD : ℕ) : Fq) = Specs.BabyJubJub.d from rfl]
  ring

theorem scalarMulVar_field (is : List Nat) (bs : List Bool)
    (hbs : 2 ^ bs.length + msbValue bs = modulus - 2) (P : Point) (hP : OnCurve P) (k : ℕ) :
    (scalarMulVar fieldOps is bs (fun i => k.testBit i) P.x P.y).run =
      ((is.foldl (Specs.BabyJubJub.step k P) Specs.BabyJubJub.zero).x,
        (is.foldl (Specs.BabyJubJub.step k P) Specs.BabyJubJub.zero).y) := by
  change (scalarMulWith fieldOps is bs
    (varBase fieldOps P.x P.y (P.x + P.y) ((coeffD : ℕ) * (P.x * P.y))) _).run = _
  rw [varBase_field]
  exact scalarMulWith_field is bs hbs P hP k

end Solution.BabyJubJubScalarMulGF2.Binary
