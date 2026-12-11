import Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Interface

namespace Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Tests

open Specs.BLS12381Fr Specs.BabyJubJub Interface

private def allowed (k : Nat) : Bool :=
  @decide (Assumptions ⟨k⟩ (fun _ _ => #[])) (by unfold Assumptions; infer_instance)

private def accepts (k outX outY : Nat) : Bool :=
  @decide (Spec ⟨k⟩ ⟨outX, outY⟩ (fun _ _ => #[])) (by unfold Spec; infer_instance)

private def bx : Nat :=
  5299619240641551281634865583518297030282874472190772894086521144482721001553
private def by_ : Nat :=
  16950150798460657717958625567821834550301663161624707787222815936182638968203

#guard allowed 0 && allowed (2 ^ scalarBits - 1)
#guard !(allowed (2 ^ scalarBits))

#guard accepts 1 bx by_
#guard !(accepts 1 (bx + q) by_)
#guard accepts order 0 1
#guard accepts (order + 1) bx by_
#guard accepts (2 ^ scalarBits - 1)
  21867181399781016431788853752631897451535868481996868905060457433454580573033
  10430189679455293670344398787914326694576604686992256148960199649036580432655

end Challenge.Instances.BabyJubJubScalarMulFixedBaseBLS12381.Tests
