import Clean.Circuit
import Clean.Utils.Tactics.ProvableStructDeriving
import Challenge.Specs.PoseidonBN254
import Challenge.Utils.F2Bits

/-!
# BN254 Poseidon over GF(2)

Each BN254 scalar is represented by 254 wires over the binary field. Wire zero
is the least significant bit. The caller supplies canonical field elements and
the circuit returns the canonical two-input Poseidon hash.
-/

namespace Challenge.Instances.PoseidonBN254GF2.Interface

open Challenge.F2Bits

/-- Bit width of a canonical BN254 scalar. -/
abbrev scalarBits : Nat := 254

structure Input (F : Type) where
  x : Vector F scalarBits
  y : Vector F scalarBits
deriving ProvableStruct

structure Output (F : Type) where
  digest : Vector F scalarBits
deriving ProvableStruct

/-- Values from the BN254 modulus through 2^254 − 1 lie outside the input domain. -/
def Assumptions (input : Input (F p2)) (_data : ProverData (F p2)) : Prop :=
  toNat input.x < ZkGolfPoseidon.modulus ∧ toNat input.y < ZkGolfPoseidon.modulus

/-- Equality of natural numbers fixes every output bit, including the high bits. -/
def Spec (input : Input (F p2)) (output : Output (F p2)) (_data : ProverData (F p2)) : Prop :=
  toNat output.digest = ZkGolfPoseidon.hash (toNat input.x) (toNat input.y)

def ProverAssumptions (input : Input (F p2)) (data : ProverData (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F p2)) (_output : Output (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  True

end Challenge.Instances.PoseidonBN254GF2.Interface
