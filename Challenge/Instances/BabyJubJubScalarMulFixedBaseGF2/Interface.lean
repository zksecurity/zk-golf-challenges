import Clean.Circuit
import Clean.Utils.Tactics.ProvableStructDeriving
import Challenge.Specs.BabyJubJub
import Challenge.Utils.F2Bits

/-!
# BabyJubJub fixed-base scalar multiplication over GF(2)

The circuit multiplies circomlib's `Base8` by a scalar given as 254 wires, least
significant bit first. Each output coordinate uses the same encoding.
-/

namespace Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface

open Challenge.F2Bits
open Specs.BabyJubJub

structure Input (F : Type) where
  k : Vector F scalarBits
deriving ProvableStruct

structure Output (F : Type) where
  x : Vector F scalarBits
  y : Vector F scalarBits
deriving ProvableStruct

/-- Every 254-bit scalar is admissible. -/
def Assumptions (_input : Input (F p2)) (_data : ProverData (F p2)) : Prop :=
  True

/-- Equality of natural numbers fixes every output bit, including the high bits. -/
def Spec (input : Input (F p2)) (output : Output (F p2)) (_data : ProverData (F p2)) : Prop :=
  let R := mul (toNat input.k) base8
  toNat output.x = R.x.val ∧ toNat output.y = R.y.val

def ProverAssumptions (input : Input (F p2)) (data : ProverData (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F p2)) (_output : Output (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  True

end Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
