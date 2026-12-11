import Challenge.Instances.BabyJubJubScalarMulGF2.Interface

/-! Check the wire encoding, the input boundaries and noncanonical outputs. -/

namespace Challenge.Instances.BabyJubJubScalarMulGF2.Tests

open Challenge.F2Bits Specs.BabyJubJub Interface

private def bits (n : Nat) : Vector (F p2) scalarBits :=
  Vector.ofFn fun i => if n.testBit i.val then 1 else 0

private def allowed (k x y : Nat) : Bool :=
  @decide (Assumptions ⟨bits k, bits x, bits y⟩ (fun _ _ => #[]))
    (by unfold Assumptions; infer_instance)

private def accepts (k x y outX outY : Nat) : Bool :=
  @decide (Spec ⟨bits k, bits x, bits y⟩ ⟨bits outX, bits outY⟩ (fun _ _ => #[]))
    (by unfold Spec; infer_instance)

-- circomlibjs v0.1.7's point p1 and its triple.
private def px : Nat :=
  17777552123799933955779906779655732241715742912184938656739573121738514868268
private def py : Nat :=
  2626589144620713026669568689430873010625803728049924121243784502389097019475
private def rx : Nat :=
  19372461775513343691590086534037741906533799473648040012278229434133483800898
private def ry : Nat :=
  9458658722007214007257525444427903161243386465067105737478306991484593958249

#guard toNat (bits (2 ^ 253 + 1)) == 2 ^ 253 + 1
#guard allowed (2 ^ scalarBits - 1) px py
-- Each coordinate bound matters on its own: these inputs fit in 254 bits and reduce to points
-- on the curve.
#guard base8.x.val + q < 2 ^ scalarBits && py + q < 2 ^ scalarBits
#guard allowed 0 base8.x.val base8.y.val
#guard !(allowed 0 (base8.x.val + q) base8.y.val)
#guard !(allowed 0 px (py + q))
#guard !(allowed 0 1 1)

#guard accepts 3 px py rx ry
#guard !(accepts 3 px py ry rx)

#guard accepts 1 px py px py
#guard !(accepts 1 px py px (py + q))

end Challenge.Instances.BabyJubJubScalarMulGF2.Tests
