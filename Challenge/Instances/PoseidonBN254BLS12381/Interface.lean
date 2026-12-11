import Challenge.Specs.BLS12381Fr
import Challenge.Specs.PoseidonBN254
import Clean.Circuit

namespace Challenge.Instances.PoseidonBN254BLS12381.Interface

open Specs.BLS12381Fr

/-- Left and right children, each packed into one BLS12-381 scalar. -/
abbrev Input := fieldPair
abbrev Output := field

/-- The caller supplies canonical BN254 scalar representatives. -/
def Assumptions (input : Input (F scalarPrime)) (_data : ProverData (F scalarPrime)) : Prop :=
  input.1.val < ZkGolfPoseidon.modulus ∧ input.2.val < ZkGolfPoseidon.modulus

/-- Equality of representatives uniquely determines the packed output. -/
def Spec (input : Input (F scalarPrime)) (output : Output (F scalarPrime))
    (_data : ProverData (F scalarPrime)) : Prop :=
  output.val = ZkGolfPoseidon.hash input.1.val input.2.val

def ProverAssumptions (input : Input (F scalarPrime)) (data : ProverData (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F scalarPrime)) (_output : Output (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop := True

end Challenge.Instances.PoseidonBN254BLS12381.Interface
