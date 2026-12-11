import Clean.Circuit
import Clean.Utils.Tactics.ProvableStructDeriving
import Challenge.Specs.BabyJubJub
import Challenge.Utils.F2Bits

/-!
# BabyJubJub scalar multiplication over GF(2)

The scalar and each coordinate occupy 254 wires, least significant bit first. The caller
supplies a canonical point on the curve; every 254-bit scalar is admissible.
-/

namespace Challenge.Instances.BabyJubJubScalarMulGF2.Interface

open Challenge.F2Bits
open Specs.BabyJubJub

structure Input (F : Type) where
  k : Vector F scalarBits
  x : Vector F scalarBits
  y : Vector F scalarBits
deriving ProvableStruct

structure Output (F : Type) where
  x : Vector F scalarBits
  y : Vector F scalarBits
deriving ProvableStruct

def point (x y : Vector (F p2) scalarBits) : Point := ⟨toNat x, toNat y⟩

def Assumptions (input : Input (F p2)) (_data : ProverData (F p2)) : Prop :=
  toNat input.x < q ∧ toNat input.y < q ∧ OnCurve (point input.x input.y)

/-- Equality of natural numbers fixes every output bit, including the high bits. -/
def Spec (input : Input (F p2)) (output : Output (F p2)) (_data : ProverData (F p2)) : Prop :=
  let R := mul (toNat input.k) (point input.x input.y)
  toNat output.x = R.x.val ∧ toNat output.y = R.y.val

def ProverAssumptions (input : Input (F p2)) (data : ProverData (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F p2)) (_output : Output (F p2))
    (_hint : ProverHint (F p2)) : Prop :=
  True

end Challenge.Instances.BabyJubJubScalarMulGF2.Interface
