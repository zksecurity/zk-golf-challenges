import Solution.BabyJubJubScalarMulFixedBaseGF2.CostProof

/-! The fixed-base circuit is the variable-base ladder with the base point's coordinates as
constants, so its products by the base become constant multiplications. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2

open Binary Builder

/-- The coordinates of `Specs.BabyJubJub.base8`. -/
def base8X : Nat :=
  5299619240641551281634865583518297030282874472190772894086521144482721001553
def base8Y : Nat :=
  16950150798460657717958625567821834550301663161624707787222815936182638968203

/-- The scalar occupies the first 254 wires. Building this list materializes the whole
netlist, so it must never run. -/
@[noinline, never_extract] def layout (width : Nat) :
    (Word W × Word W) × Array (Compiler.Gate K) :=
  (scalarMulFixed (gates width) base8X base8Y (.ofFn fun i => .wire i.val)).run #[]

def layoutCount := scalarMulCount (List.range 254).reverse invBits windowCount

theorem count_layout (w : Nat) : (layout w).2.size = layoutCount := by
  have h := adds_scalarMulWith w (List.range 254).reverse invBits (fixedBase_cost w base8X base8Y)
    (wireAt (gates w) (Vector.ofFn fun i => .wire i.val))
  unfold Adds at h
  have h₀ := h #[]
  rw [Array.size_empty, Nat.zero_add] at h₀
  exact h₀

theorem layoutCount_eq : layoutCount = 564375046 := by decide +kernel

end Solution.BabyJubJubScalarMulFixedBaseGF2
