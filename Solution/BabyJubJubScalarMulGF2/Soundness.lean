import Solution.BabyJubJubScalarMulGF2.LadderRefinement
import Solution.BabyJubJubScalarMulGF2.Wires
import Solution.BabyJubJubScalarMulGF2.Netlist
import Challenge.Instances.BabyJubJubScalarMulGF2.Interface

namespace Solution.BabyJubJubScalarMulGF2

open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Binary Builder

/-- `x` then `y`, in the order of `toElements`. -/
def outputs (plan : (Word W × Word W) × Array (Compiler.Gate K)) :
    Vector (Compiler.Linear K) (size Output) :=
  plan.1.1 ++ plan.1.2

private theorem layout_expansion (width : Nat) : layout width =
    (scalarMul (gates width) (Vector.ofFn fun i => .wire i.val)
      (Vector.ofFn fun i => .wire (254 + i.val)) (Vector.ofFn fun i => .wire (508 + i.val))).run
      #[] := rfl

attribute [local irreducible] layout

private theorem fromElements_split (a b : Vector K 254) :
    fromElements (M := Output) (a ++ b : Vector K (size Output)) = ⟨a, b⟩ :=
  ProvableType.fromElements_toElements (M := Output) ⟨a, b⟩

/-- The netlist's output, decoded, is the spec's `[k]P`. This also checks the order of the
three input buses. -/
private theorem result_correct (input : Input K) (data : ProverData K)
    (h : Assumptions input data) :
    Spec input (fromElements (M := Output)
      (Netlist.result (layout 762).2.toList (outputs (layout 762)) input)) data := by
  let xs := (toElements input).toArray
  have hxs : xs = input.k.toArray ++ (input.x.toArray ++ input.y.toArray) := rfl
  have hsize : xs.size = 762 := by simp [hxs, Specs.BabyJubJub.scalarBits]
  let kw : Word W := .ofFn fun i => .wire i.val
  let xw : Word W := .ofFn fun i => .wire (254 + i.val)
  let yw : Word W := .ofFn fun i => .wire (508 + i.val)
  have hk : WordRep xs kw (bits input.k) := fun i => by
    have he := representedWire (xs := xs) (i := i.val) (by omega)
    simpa [kw, bits, hxs, Array.getElem_append, i.isLt] using he
  have hx : WordRep xs xw (bits input.x) := fun i => by
    have he := representedWire (xs := xs) (i := 254 + i.val) (by omega)
    simpa [xw, bits, hxs, Array.getElem_append, Specs.BabyJubJub.scalarBits] using he
  have hy : WordRep xs yw (bits input.y) := fun i => by
    have he := representedWire (xs := xs) (i := 508 + i.val) (by omega)
    have h₁ : ¬508 + i.val < 254 := by omega
    have h₂ : ¬508 + i.val - 254 < 254 := by omega
    have h₃ : 508 + i.val - 254 - 254 = i.val := by omega
    simpa [yw, bits, hxs, Array.getElem_append, Specs.BabyJubJub.scalarBits, h₁, h₂, h₃] using he
  have hbits (i : Nat) :
      Represents xs (wireAt (gates xs.size) kw i) ((toNat input.k).testBit i) := by
    have h' := atRule (xs := xs) hk i
    rwa [wireAt_bits] at h'
  have hxe : WordEnc xs xw (point input.x input.y).x := by
    change WordRep xs xw (enc (toNat input.x : Fq))
    rw [← bits_enc input.x h.1]
    exact hx
  have hye : WordEnc xs yw (point input.x input.y).y := by
    change WordRep xs yw (enc (toNat input.y : Fq))
    rw [← bits_enc input.y h.2.1]
    exact hy
  have hrun := scalarMulVarRule (wordSimulates xs) (List.range 254).reverse invBits _ _ hbits
    hxe hye #[] (Later.refl xs)
  have hrep := hrun.holds
  have hmul : Specs.BabyJubJub.mul (toNat input.k) (point input.x input.y) =
      (List.range 254).reverse.foldl (Specs.BabyJubJub.step (toNat input.k)
        (point input.x input.y)) Specs.BabyJubJub.zero := rfl
  rw [scalarMulVar_field _ _ invBits_exponent _ h.2.2, ← hmul] at hrep
  change PairRel WordEnc (values xs ((scalarMul (gates xs.size) kw xw yw).run #[]).2)
    ((scalarMul (gates xs.size) kw xw yw).run #[]).1 _ at hrep
  rw [hsize, ← layout_expansion] at hrep
  have hout : Netlist.result (layout 762).2.toList (outputs (layout 762)) input =
      ((layout 762).1.1.map (Compiler.Linear.value (values xs (layout 762).2)) ++
        (layout 762).1.2.map (Compiler.Linear.value (values xs (layout 762).2)) :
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
      (Netlist.circuit (K := F p2) (Input := Input) (layout 762).2.toList (outputs (layout 762)))
      Assumptions Spec := by
  intro n env vars input hi ha hh
  obtain ⟨out, req⟩ := Netlist.sound _ _ Assumptions n env vars input hi ha hh
  refine ⟨?_, req⟩
  rw [out]
  exact result_correct input _ ha

end Solution.BabyJubJubScalarMulGF2
