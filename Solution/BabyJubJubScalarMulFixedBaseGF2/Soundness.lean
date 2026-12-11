import Solution.BabyJubJubScalarMulFixedBaseGF2.Layout
import Solution.BabyJubJubScalarMulFixedBaseGF2.LadderRefinement
import Solution.BabyJubJubScalarMulFixedBaseGF2.Netlist
import Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface

namespace Solution.BabyJubJubScalarMulFixedBaseGF2

open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Binary Builder

/-- `x` then `y`, in the order of `toElements`. -/
def outputs (plan : (Word W × Word W) × Array (Compiler.Gate K)) :
    Vector (Compiler.Linear K) (size Output) :=
  plan.1.1 ++ plan.1.2

private theorem layout_expansion (width : Nat) : layout width =
    (scalarMulFixed (gates width) base8X base8Y (Vector.ofFn fun i => .wire i.val)).run #[] := rfl

attribute [local irreducible] layout

private theorem fromElements_split (a b : Vector K 254) :
    fromElements (M := Output) (a ++ b : Vector K (size Output)) = ⟨a, b⟩ :=
  ProvableType.fromElements_toElements (M := Output) ⟨a, b⟩

private theorem base8_eq :
    (⟨(base8X : Fq), (base8Y : Fq)⟩ : Specs.BabyJubJub.Point) = Specs.BabyJubJub.base8 := rfl

/-- The netlist's output, decoded, is `[k]·base8`. -/
private theorem result_correct (input : Input K) (data : ProverData K) :
    Spec input (fromElements (M := Output)
      (Netlist.result (layout 254).2.toList (outputs (layout 254)) input)) data := by
  let xs := (toElements input).toArray
  have hxs : xs = input.k.toArray := rfl
  have hsize : xs.size = 254 := by simp [hxs, Specs.BabyJubJub.scalarBits]
  let kw : Word W := .ofFn fun i => .wire i.val
  have hk : WordRep xs kw (bits input.k) := fun i => by
    have he := representedWire (xs := xs) (i := i.val) (by simp [hsize])
    simpa [kw, bits, hxs] using he
  have hbits (i : Nat) :
      Represents xs (wireAt (gates xs.size) kw i) ((toNat input.k).testBit i) := by
    have h' := atRule (xs := xs) hk i
    rwa [wireAt_bits] at h'
  have hrun := scalarMulWithRule (wordSimulates xs) (List.range 254).reverse invBits
    (fixedBaseSim (wordSimulates xs) base8X base8Y xs) _ _ hbits #[] (Later.refl xs)
  have hrep := hrun.holds
  have hmul : Specs.BabyJubJub.mul (toNat input.k) Specs.BabyJubJub.base8 =
      (List.range 254).reverse.foldl (Specs.BabyJubJub.step (toNat input.k)
        Specs.BabyJubJub.base8) Specs.BabyJubJub.zero := rfl
  rw [fixedBase_field, base8_eq,
    scalarMulWith_field _ _ invBits_exponent _ Edwards.base8_onCurve, ← hmul] at hrep
  change PairRel WordEnc (values xs ((scalarMulFixed (gates xs.size) base8X base8Y kw).run #[]).2)
    ((scalarMulFixed (gates xs.size) base8X base8Y kw).run #[]).1 _ at hrep
  rw [hsize, ← layout_expansion] at hrep
  have hout : Netlist.result (layout 254).2.toList (outputs (layout 254)) input =
      ((layout 254).1.1.map (Compiler.Linear.value (values xs (layout 254).2)) ++
        (layout 254).1.2.map (Compiler.Linear.value (values xs (layout 254).2)) :
        Vector K (size Output)) := by
    simp only [Netlist.result, outputs, Vector.map_append]
    rfl
  rw [hout, fromElements_split]
  simp only [Spec]
  exact decode_pair hrep

/-- Stated over `F p2` rather than its abbreviation `K`: the kernel compares the two by
unfolding, which would evaluate the netlist. -/
theorem circuitSoundness :
    GeneralFormalCircuit.Soundness (F p2)
      (Netlist.circuit (K := F p2) (Input := Input) (layout 254).2.toList (outputs (layout 254)))
      Assumptions Spec := by
  intro n env vars input hi ha hh
  obtain ⟨out, req⟩ := Netlist.sound _ _ Assumptions n env vars input hi ha hh
  refine ⟨?_, req⟩
  rw [out]
  exact result_correct input _

end Solution.BabyJubJubScalarMulFixedBaseGF2
