import Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface

namespace Challenge.Instances.BabyJubJubScalarMulBLS12381.Tests

open Specs.BLS12381Fr Specs.BabyJubJub Interface

private def allowed (k x y : Nat) : Bool :=
  @decide (Assumptions ⟨k, x, y⟩ (fun _ _ => #[])) (by unfold Assumptions; infer_instance)

private def accepts (k x y outX outY : Nat) : Bool :=
  @decide (Spec ⟨k, x, y⟩ ⟨outX, outY⟩ (fun _ _ => #[])) (by unfold Spec; infer_instance)

-- circomlibjs v0.1.7's point p1 and its triple.
private def px : Nat :=
  17777552123799933955779906779655732241715742912184938656739573121738514868268
private def py : Nat :=
  2626589144620713026669568689430873010625803728049924121243784502389097019475
private def rx : Nat :=
  19372461775513343691590086534037741906533799473648040012278229434133483800898
private def ry : Nat :=
  9458658722007214007257525444427903161243386465067105737478306991484593958249

#guard allowed 0 0 1
#guard allowed (2 ^ scalarBits - 1) px py
#guard !(allowed (2 ^ scalarBits) px py)
#guard !(allowed 3 (px + q) py)
#guard !(allowed 3 px (py + q))
#guard !(allowed 3 1 1)

-- The host has room to distinguish each coordinate from the same value plus q.
#guard rx + q < scalarPrime && ry + q < scalarPrime
#guard accepts 3 px py rx ry
#guard !(accepts 3 px py (rx + q) ry)
#guard !(accepts 3 px py rx (ry + q))
#guard !(accepts 3 px py ry rx)
#guard accepts 0 px py 0 1

end Challenge.Instances.BabyJubJubScalarMulBLS12381.Tests
