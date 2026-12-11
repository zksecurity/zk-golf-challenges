import Challenge.Specs.BLS12381Fr
import Challenge.Specs.BabyJubJub
import Clean.Circuit
import Clean.Utils.Tactics.ProvableStructDeriving

/-!
# BabyJubJub fixed-base scalar multiplication over BLS12-381

The circuit multiplies circomlib's `Base8` by a 254-bit scalar held in one wire of the
BLS12-381 scalar field. Each output coordinate is a canonical BN254 scalar in one wire.
-/

namespace Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface

open Specs.BLS12381Fr
open Specs.BabyJubJub

structure Input (F : Type) where
  k : F
deriving ProvableStruct

structure Output (F : Type) where
  x : F
  y : F
deriving ProvableStruct

def Assumptions (input : Input (F scalarPrime)) (_data : ProverData (F scalarPrime)) : Prop :=
  input.k.val < 2 ^ scalarBits

/-- Equality of representatives fixes each packed output coordinate. -/
def Spec (input : Input (F scalarPrime)) (output : Output (F scalarPrime))
    (_data : ProverData (F scalarPrime)) : Prop :=
  let R := mul input.k.val base8
  output.x.val = R.x.val ∧ output.y.val = R.y.val

def ProverAssumptions (input : Input (F scalarPrime)) (data : ProverData (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F scalarPrime)) (_output : Output (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop := True

end Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface
