import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

/-! The schedule run on `ZMod q` values is the trusted scalar multiplication. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Schedule

open Specs.BabyJubJub (Fq Point)

/-- Packed and limb values both read as elements of `ZMod q`, bits as booleans. -/
def fieldArithmetic : Arithmetic Id Bool Fq Fq where
  const := Nat.cast
  constLimbs := Nat.cast
  pack := id
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := fun a b => a * b⁻¹
  select := fun b s t => if b then s else t

/-- The coordinates of a point, the shape the schedule carries. -/
def coords (P : Point) : Fq × Fq := (P.x, P.y)

theorem edwardsAdd_eq (P Q : Point) :
    (edwardsAdd fieldArithmetic (coords P) (coords Q)).run =
      coords (Specs.BabyJubJub.add P Q) := by
  simp only [edwardsAdd, fieldArithmetic, coords, Specs.BabyJubJub.add, Specs.BabyJubJub.a,
    Specs.BabyJubJub.d, Id.run, bind, pure, id, Nat.cast_one, Nat.cast_ofNat, Prod.mk.injEq]
  constructor <;> ring

theorem edwardsDouble_eq (P : Point) :
    (edwardsDouble fieldArithmetic (coords P)).run = coords (Specs.BabyJubJub.add P P) := by
  simp only [edwardsDouble, fieldArithmetic, coords, Specs.BabyJubJub.add, Specs.BabyJubJub.a,
    Specs.BabyJubJub.d, Id.run, bind, pure, id, Nat.cast_one, Nat.cast_ofNat, Prod.mk.injEq]
  constructor <;> ring

/-- The trusted step with the bit already read off the scalar. -/
def stepBit (P acc : Point) (b : Bool) : Point :=
  let doubled := Specs.BabyJubJub.add acc acc
  if b then Specs.BabyJubJub.add doubled P else doubled

theorem step_eq (P acc : Point) (b : Bool) :
    (step fieldArithmetic (coords P) (coords acc) b).run = coords (stepBit P acc b) := by
  change (fieldArithmetic.select b
      (edwardsAdd fieldArithmetic (edwardsDouble fieldArithmetic (coords acc)).run
        (coords P)).run.1
      (edwardsDouble fieldArithmetic (coords acc)).run.1,
    fieldArithmetic.select b
      (edwardsAdd fieldArithmetic (edwardsDouble fieldArithmetic (coords acc)).run
        (coords P)).run.2
      (edwardsDouble fieldArithmetic (coords acc)).run.2) = _
  rw [edwardsDouble_eq, edwardsAdd_eq]
  cases b <;> rfl

theorem foldl_eq (P : Point) (bs : List Bool) (acc : Point) :
    (bs.foldlM (m := Id) (fun a b => step fieldArithmetic (coords P) a b) (coords acc)).run =
      coords (bs.foldl (stepBit P) acc) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    change (bs.foldlM (m := Id) _ (step fieldArithmetic (coords P) (coords acc) b).run).run = _
    rw [step_eq, ih]

/-- The schedule over the scalar's bits, most significant first, is `mul`. -/
theorem run_eq_mul (k : ℕ) (P : Point) :
    (run fieldArithmetic ((List.range Specs.BabyJubJub.scalarBits).reverse.map k.testBit)
      (coords P)).run = coords (Specs.BabyJubJub.mul k P) := by
  have h0 : ((fieldArithmetic.constLimbs 0, fieldArithmetic.constLimbs 1) : Fq × Fq) =
      coords Specs.BabyJubJub.zero := by
    simp [fieldArithmetic, coords, Specs.BabyJubJub.zero]
  unfold run
  rw [h0, foldl_eq, List.foldl_map]
  rfl

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Schedule
