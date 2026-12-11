import Challenge.Instances.PoseidonBN254GF2.Interface

/-! Check the wire encoding at both input boundaries and on a noncanonical digest. -/

namespace Challenge.Instances.PoseidonBN254GF2.Tests

open Challenge.F2Bits Interface

private def bits (n : Nat) : Vector (F p2) scalarBits :=
  Vector.ofFn fun i => if n.testBit i.val then 1 else 0

private def allowed (x y : Nat) : Bool :=
  @decide (Assumptions ⟨bits x, bits y⟩ (fun _ _ => #[]))
    (by unfold Assumptions; infer_instance)

private def accepts (x y digest : Nat) : Bool :=
  @decide (Spec ⟨bits x, bits y⟩ ⟨bits digest⟩ (fun _ _ => #[]))
    (by unfold Spec; infer_instance)

#guard toNat (bits (2^253 + 1)) == 2^253 + 1
#guard allowed (ZkGolfPoseidon.modulus - 1) (ZkGolfPoseidon.modulus - 1)
#guard !(allowed ZkGolfPoseidon.modulus 0)
#guard !(allowed 0 ZkGolfPoseidon.modulus)

-- Circomlibjs v0.1.7's hash of (0, 2) is small enough that adding p still fits in 254 bits.
private def expected : Nat :=
  2880267324379083211003711846109758816603512686880465299264402977825519968696

#guard expected + ZkGolfPoseidon.modulus < 2^scalarBits
#guard accepts 0 2 expected
#guard !(accepts 0 2 (expected + ZkGolfPoseidon.modulus))

end Challenge.Instances.PoseidonBN254GF2.Tests
