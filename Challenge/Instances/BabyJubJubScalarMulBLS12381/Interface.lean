import Challenge.Specs.BLS12381Fr
import Challenge.Specs.BabyJubJub
import Clean.Circuit
import Clean.Utils.Tactics.ProvableStructDeriving

/-!
# BabyJubJub scalar multiplication over BLS12-381

Each BN254 scalar, and the 254-bit multiplier, occupies one wire of the BLS12-381 scalar
field. The caller supplies a canonical point on the curve.
-/

namespace Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface

open Specs.BLS12381Fr
open Specs.BabyJubJub

structure Input (F : Type) where
  k : F
  x : F
  y : F
deriving ProvableStruct

structure Output (F : Type) where
  x : F
  y : F
deriving ProvableStruct

def point (x y : F scalarPrime) : Point := ⟨x.val, y.val⟩

def Assumptions (input : Input (F scalarPrime)) (_data : ProverData (F scalarPrime)) : Prop :=
  input.k.val < 2 ^ scalarBits ∧ input.x.val < q ∧ input.y.val < q ∧
    OnCurve (point input.x input.y)

/-- Equality of representatives fixes each packed output coordinate. -/
def Spec (input : Input (F scalarPrime)) (output : Output (F scalarPrime))
    (_data : ProverData (F scalarPrime)) : Prop :=
  let R := mul input.k.val (point input.x input.y)
  output.x.val = R.x.val ∧ output.y.val = R.y.val

def ProverAssumptions (input : Input (F scalarPrime)) (data : ProverData (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop :=
  Assumptions input data

def ProverSpec (_input : Input (F scalarPrime)) (_output : Output (F scalarPrime))
    (_hint : ProverHint (F scalarPrime)) : Prop := True

end Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface
