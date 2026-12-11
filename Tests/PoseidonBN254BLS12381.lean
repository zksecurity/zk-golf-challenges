import Challenge.Instances.PoseidonBN254BLS12381.Interface

namespace Challenge.Instances.PoseidonBN254BLS12381.Tests

open Specs.BLS12381Fr Interface

private def allowed (x y : Nat) : Bool :=
  @decide (Assumptions (x, y) (fun _ _ => #[])) (by unfold Assumptions; infer_instance)

private def accepts (x y digest : Nat) : Bool :=
  @decide (Spec (x, y) digest (fun _ _ => #[])) (by unfold Spec; infer_instance)

#guard allowed 0 0
#guard allowed (ZkGolfPoseidon.modulus - 1) (ZkGolfPoseidon.modulus - 1)
#guard !(allowed ZkGolfPoseidon.modulus 0)
#guard !(allowed 0 ZkGolfPoseidon.modulus)
#guard !(allowed (scalarPrime - 1) (scalarPrime - 1))

private def expected : Nat :=
  7853200120776062878684798364095072458815029376092732009249414926327459813530

-- The host has enough room to distinguish the correct digest from digest + p.
#guard expected + ZkGolfPoseidon.modulus < scalarPrime
#guard accepts 1 2 expected
#guard !(accepts 1 2 (expected + ZkGolfPoseidon.modulus))
#guard !(accepts 2 1 expected)

end Challenge.Instances.PoseidonBN254BLS12381.Tests
