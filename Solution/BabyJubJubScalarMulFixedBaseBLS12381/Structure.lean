import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape

/-! Rank-one rows, IR witnesses and affine outputs, certified in one traversal. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Challenge.CostR1CS Challenge.WitgenIR

namespace Shape

/-- The IR condition holds for arbitrary inputs. When inputs are affine, the
same traversal also certifies that the rows are rank-one and the output is affine. -/
structure Checked {α : Type} (aff : Prop) (c : Circuit Host α) (post : α → Prop) : Prop where
  rank : aff → IsR1CSCirc c
  ir : UsesIRCirc c
  output : ∀ n, aff → post (c.output n)

variable {α β : Type} {aff : Prop}

theorem Checked.pure {p : α → Prop} (a : α) (ha : aff → p a) : Checked aff (pure a) p :=
  ⟨fun _ => IsR1CSCirc.pure _, UsesIRCirc.pure _, fun _ => ha⟩

theorem Checked.bind {p : α → Prop} {q : β → Prop} {c : Circuit Host α}
    {f : α → Circuit Host β} (h : Checked aff c p)
    (hf : ∀ v, (aff → p v) → Checked aff (f v) q) : Checked aff (c >>= f) q where
  rank ha := IsR1CSCirc.bind_out (h.rank ha) fun n => (hf _ (h.output n)).rank ha
  ir n := by
    rw [Circuit.bind_operations_eq, operationsUseIR_append]
    exact ⟨h.ir n, (hf _ (h.output n)).ir _⟩
  output n := (hf _ (h.output n)).output _

theorem Checked.foldM {γ : Type} {p : α → Prop} (f : α → γ → Circuit Host α) (is : List γ)
    (s : α) (hs : aff → p s) (hf : ∀ v, (aff → p v) → ∀ i ∈ is, Checked aff (f v i) p) :
    Checked aff (is.foldlM f s) p := by
  induction is generalizing s with
  | nil => exact Checked.pure _ hs
  | cons i is ih =>
    exact Checked.bind (hf s hs i List.mem_cons_self) fun v hv =>
      ih v hv fun w hw j hj => hf w hw j (List.mem_cons_of_mem _ hj)

theorem constWord_affine (k : Nat) : AffineW (constWord k) := by
  intro i hi
  change Affine ((Vector.ofFn (fun j : Fin 4 => constWire (k / 2 ^ (64 * j.val) % 2^64)))[i])
  rw [Vector.getElem_ofFn]
  exact Affine.const _

theorem pack_affine (a : Word) (h : AffineW a) : Affine (pack a) :=
  affine_finFoldl' _ _ Affine.zero fun _ i ha => ha.add ((h i i.isLt).fconst_mul _)

theorem witnessField_checked (e : Witgen.FExpr Host) :
    Checked aff (Circuit.witnessField e) Affine :=
  ⟨fun _ => IsR1CSCirc.witnessField _, UsesIRCirc.witnessField _,
    fun n _ => affine_witnessField_output _ n⟩

theorem witnessIR_checked (ir : Witgen.WitgenIR Host 4) (h : IsIR ir) :
    Checked aff (witnessIR (fields 4) ir) AffineW :=
  ⟨fun _ => IsR1CSCirc.witnessIR (fields 4) ir, UsesIRCirc.witnessIR (fields 4) ir h,
    fun n _ => affineW_varFromOffset 4 n⟩

theorem eq_checked (x y : Wire) (h : aff → isR1CSRow (x - y)) :
    Checked aff (x === y) (fun _ => True) :=
  ⟨fun ha => BigIntShape.isR1CS_assertEqField (h ha), BigIntShape.usesIR_assertEqField _ _,
    fun _ _ => trivial⟩

theorem bits_checked (x : Wire) (hx : aff → Affine x) :
    Checked aff (Gadgets.toBits 254 (by decide) x) AffineW where
  rank ha := BigIntShape.isR1CS_toBits_sub _ _ _ (hx ha)
  ir := BigIntShape.usesIR_toBits_sub _ _ _
  output n _ := affineW_varFromOffset 254 n

theorem unpack_checked (x : Wire) (hx : aff → Affine x) : Checked aff (unpack x) AffineW := by
  unfold unpack
  apply Checked.bind (bits_checked x hx)
  intro bs hb
  apply Checked.pure
  intro ha i hi
  change Affine ((Vector.ofFn (fun k : Fin 4 => Fin.foldl 64 (fun sum j =>
    sum + constWire (2^j.val) * (bs[64*k.val+j.val]?).getD 0) 0))[i])
  rw [Vector.getElem_ofFn]
  apply affine_finFoldl' _ _ Affine.zero
  intro z j hz
  apply hz.add
  apply Affine.fconst_mul
  by_cases h : 64*i+j.val < 254
  · simpa [h] using hb ha (64*i+j.val) h
  · simpa [h] using (Affine.zero (F := Host))

theorem add_checked (x y : Wire) (hx : aff → Affine x) (hy : aff → Affine y) :
    Checked aff (add x y) Affine := by
  unfold add
  apply Checked.bind (witnessField_checked _)
  intro carry hc
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hc h) ((hc h).sub (Affine.const 1)) Affine.zero)
  intro _ _
  have hr : aff → Affine ((x+y) - carry * constWire q) :=
    fun h => ((hx h).add (hy h)).sub ((hc h).mul_fconst _)
  apply Checked.bind (witnessField_checked _)
  intro d hd
  have hsum := fun h => (hx h).add (hy h)
  have hlo : aff → Affine (constWire (q-1) - (x+y)) := fun h => (Affine.const _).sub (hsum h)
  have hhi : aff → Affine ((x+y)-constWire q) := fun h => (hsum h).sub (Affine.const _)
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hc h) ((hhi h).sub (hlo h)) ((hd h).sub (hlo h)))
  intro _ _
  apply Checked.bind (bits_checked _ hd)
  intro _ _
  exact Checked.pure _ hr

theorem sub_checked (x y : Wire) (hx : aff → Affine x) (hy : aff → Affine y) :
    Checked aff (sub x y) Affine := by
  unfold sub
  apply Checked.bind (witnessField_checked _)
  intro borrow hb
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hb h) ((hb h).sub (Affine.const 1)) Affine.zero)
  intro _ _
  have hlo : aff → Affine (x - y) := fun h => (hx h).sub (hy h)
  have hhi : aff → Affine (y - x - constWire 1) := fun h => ((hy h).sub (hx h)).sub (Affine.const _)
  apply Checked.bind (witnessField_checked _)
  intro d hd
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hb h) ((hhi h).sub (hlo h)) ((hd h).sub (hlo h)))
  intro _ _
  apply Checked.bind (bits_checked _ hd)
  intro _ _
  exact Checked.pure _ fun h => (hlo h).add ((hb h).mul_fconst _)

theorem mul_checked (a b : Word) (ha : aff → AffineW a) (hb : aff → AffineW b) :
    Checked aff (mul a b) AffineW :=
  ⟨fun h => BigIntShape.isR1CS_sub_mulMod _ _ (ha h) (hb h) (constWord_affine _),
    BigIntShape.usesIR_sub_mulMod _ _, fun n _ => BigIntShape.affineW_sub_mulMod _ _ n⟩

theorem muxLimb_checked (b s t : Wire) (hb : aff → Affine b) (hs : aff → Affine s)
    (ht : aff → Affine t) : Checked aff (muxLimb b s t) Affine := by
  unfold muxLimb
  apply Checked.bind (witnessField_checked _)
  intro o ho
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hb h) ((hs h).sub (ht h)) ((ho h).sub (ht h)))
  intro _ _
  exact Checked.pure _ ho

private theorem vec4 {x y z w : Wire} (hx : Affine x) (hy : Affine y) (hz : Affine z)
    (hw : Affine w) : AffineW (#v[x, y, z, w] : Word) := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem select_checked (b : Wire) (s t : Word) (hb : aff → Affine b) (hs : aff → AffineW s)
    (ht : aff → AffineW t) : Checked aff (select b s t) AffineW := by
  unfold select
  apply Checked.bind (muxLimb_checked _ _ _ hb (fun h => hs h 0 (by omega))
    (fun h => ht h 0 (by omega)))
  intro o0 h0
  apply Checked.bind (muxLimb_checked _ _ _ hb (fun h => hs h 1 (by omega))
    (fun h => ht h 1 (by omega)))
  intro o1 h1
  apply Checked.bind (muxLimb_checked _ _ _ hb (fun h => hs h 2 (by omega))
    (fun h => ht h 2 (by omega)))
  intro o2 h2
  apply Checked.bind (muxLimb_checked _ _ _ hb (fun h => hs h 3 (by omega))
    (fun h => ht h 3 (by omega)))
  intro o3 h3
  exact Checked.pure _ fun h => vec4 (h0 h) (h1 h) (h2 h) (h3 h)

theorem isZero_checked (x : Wire) (hx : aff → Affine x) : Checked aff (isZero x) Affine := by
  unfold isZero
  apply Checked.bind (witnessField_checked _)
  intro inv hinv
  apply Checked.bind (witnessField_checked _)
  intro z hz
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hx h) (hinv h) ((Affine.const 1).sub (hz h)))
  intro _ _
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hx h) (hz h) Affine.zero)
  intro _ _
  exact Checked.pure _ hz

theorem sumLow_affine (Sqn : Vector Wire 7) (r : Word) (hS : AffineW Sqn) (hr : AffineW r) :
    AffineW (sumLow Sqn r) := by
  intro i hi
  by_cases h4 : i < 4
  · rw [sumLow_low Sqn r ⟨i, h4⟩]
    exact (hS i hi).add (hr i h4)
  · rw [sumLow_high Sqn r i hi (by omega)]
    exact hS i hi

theorem productCheck_checked (a b r : Word) (ha : aff → AffineW a) (hb : aff → AffineW b)
    (hr : aff → AffineW r) : Checked aff (productCheck a b r) (fun _ => True) := by
  unfold productCheck
  apply Checked.bind (p := AffineW) ⟨fun _ => BigIntShape.IsR1CSCirc.witnessProgramVec 4 _,
    UsesIRCirc.witnessVectorProgram 4 _, fun n _ => BigIntShape.affineW_witnessProgramVec _ n⟩
  intro k hk
  apply Checked.bind (p := fun _ => True)
    ⟨fun h => BigIntShape.isR1CS_assertion_normalize _ _ (hk h),
      BigIntShape.usesIR_assertion_normalize _ _, fun _ _ => trivial⟩
  intro _ _
  apply Checked.bind (p := AffineW)
    ⟨fun h => BigIntShape.isR1CS_witnessedMul a b (ha h) (hb h), BigIntShape.usesIR_witnessedMul a b,
      fun n _ => BigIntShape.affineW_witnessedMul_output a b n⟩
  intro Pc hPc
  apply Checked.bind (p := AffineW)
    ⟨fun h => BigIntShape.isR1CS_witnessedMul k _ (hk h) (constWord_affine _),
      BigIntShape.usesIR_witnessedMul k _, fun n _ => BigIntShape.affineW_witnessedMul_output k _ n⟩
  intro Sqn hSqn
  exact ⟨fun h => BigIntShape.isR1CS_assertion_eqViaCarries _ ⟨Pc, sumLow Sqn r⟩ (hPc h)
      (sumLow_affine Sqn r (hSqn h) (hr h)),
    BigIntShape.usesIR_assertion_eqViaCarries _ _, fun _ _ => trivial⟩

theorem div_checked (num den : Wire) (hn : aff → Affine num) (hd : aff → Affine den) :
    Checked aff (div num den) AffineW := by
  unfold div
  apply Checked.bind (isZero_checked _ hd)
  intro z hz
  apply Checked.bind (witnessField_checked _)
  intro ns hns
  apply Checked.bind (eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (hz h) (hn h) ((hn h).sub (hns h)))
  intro _ _
  apply Checked.bind (witnessIR_checked _ (isIR_quotientIR _ _))
  intro out hout
  apply Checked.bind (p := fun _ => True)
    ⟨fun h => BigIntShape.isR1CS_assertion_normalize _ _ (hout h),
      BigIntShape.usesIR_assertion_normalize _ _, fun _ _ => trivial⟩
  intro _ _
  apply Checked.bind (p := fun _ => True)
    ⟨fun h => BigIntShape.isR1CS_assertion_lessThan _ ⟨out, constWord q⟩ (hout h)
        (constWord_affine _),
      BigIntShape.usesIR_assertion_lessThan _ _, fun _ _ => trivial⟩
  intro _ _
  apply Checked.bind (unpack_checked _ fun h => (hd h).add (hz h))
  intro dl hdl
  apply Checked.bind (unpack_checked _ hns)
  intro nl hnl
  apply Checked.bind (productCheck_checked _ _ _ hdl hout hnl)
  intro _ _
  exact Checked.pure _ hout

/-- Both coordinates of a limb point are affine. -/
def PointAffine (P : Word × Word) : Prop := AffineW P.1 ∧ AffineW P.2

theorem edwardsAdd_checked (P Q : Word × Word) (hP : aff → PointAffine P)
    (hQ : aff → PointAffine Q) :
    Checked aff (Schedule.edwardsAdd arithmetic P Q) PointAffine := by
  unfold Schedule.edwardsAdd
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).1) (fun h => (hQ h).2))
  intro beta hbeta
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).2) (fun h => (hQ h).1))
  intro gamma hgamma
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).1) (fun h => (hQ h).1))
  intro xx hxx
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).2) (fun h => (hQ h).2))
  intro yy hyy
  apply Checked.bind (mul_checked _ _ hxx hyy)
  intro tau htau
  apply Checked.bind (mul_checked _ _ htau fun _ => constWord_affine _)
  intro dtau hdtau
  apply Checked.bind (mul_checked _ _ hxx fun _ => constWord_affine _)
  intro axx haxx
  apply Checked.bind (add_checked _ _ (fun h => pack_affine _ (hbeta h))
    (fun h => pack_affine _ (hgamma h)))
  intro num1 hnum1
  apply Checked.bind (add_checked _ _ (fun _ => Affine.const _)
    (fun h => pack_affine _ (hdtau h)))
  intro den1 hden1
  apply Checked.bind (sub_checked _ _ (fun h => pack_affine _ (hyy h))
    (fun h => pack_affine _ (haxx h)))
  intro num2 hnum2
  apply Checked.bind (sub_checked _ _ (fun _ => Affine.const _)
    (fun h => pack_affine _ (hdtau h)))
  intro den2 hden2
  apply Checked.bind (div_checked _ _ hnum1 hden1)
  intro x hx
  apply Checked.bind (div_checked _ _ hnum2 hden2)
  intro y hy
  exact Checked.pure _ fun h => ⟨hx h, hy h⟩

theorem edwardsDouble_checked (P : Word × Word) (hP : aff → PointAffine P) :
    Checked aff (Schedule.edwardsDouble arithmetic P) PointAffine := by
  unfold Schedule.edwardsDouble
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).1) (fun h => (hP h).2))
  intro beta hbeta
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).1) (fun h => (hP h).1))
  intro xx hxx
  apply Checked.bind (mul_checked _ _ (fun h => (hP h).2) (fun h => (hP h).2))
  intro yy hyy
  apply Checked.bind (mul_checked _ _ hxx hyy)
  intro tau htau
  apply Checked.bind (mul_checked _ _ htau fun _ => constWord_affine _)
  intro dtau hdtau
  apply Checked.bind (mul_checked _ _ hxx fun _ => constWord_affine _)
  intro axx haxx
  apply Checked.bind (add_checked _ _ (fun h => pack_affine _ (hbeta h))
    (fun h => pack_affine _ (hbeta h)))
  intro num1 hnum1
  apply Checked.bind (add_checked _ _ (fun _ => Affine.const _)
    (fun h => pack_affine _ (hdtau h)))
  intro den1 hden1
  apply Checked.bind (sub_checked _ _ (fun h => pack_affine _ (hyy h))
    (fun h => pack_affine _ (haxx h)))
  intro num2 hnum2
  apply Checked.bind (sub_checked _ _ (fun _ => Affine.const _)
    (fun h => pack_affine _ (hdtau h)))
  intro den2 hden2
  apply Checked.bind (div_checked _ _ hnum1 hden1)
  intro x hx
  apply Checked.bind (div_checked _ _ hnum2 hden2)
  intro y hy
  exact Checked.pure _ fun h => ⟨hx h, hy h⟩

theorem step_checked (P acc : Word × Word) (b : Wire) (hP : aff → PointAffine P)
    (hacc : aff → PointAffine acc) (hb : aff → Affine b) :
    Checked aff (Schedule.step arithmetic P acc b) PointAffine := by
  unfold Schedule.step
  apply Checked.bind (edwardsDouble_checked _ hacc)
  intro D hD
  apply Checked.bind (edwardsAdd_checked _ _ hD hP)
  intro S hS
  apply Checked.bind (select_checked _ _ _ hb (fun h => (hS h).1) (fun h => (hD h).1))
  intro x hx
  apply Checked.bind (select_checked _ _ _ hb (fun h => (hS h).2) (fun h => (hD h).2))
  intro y hy
  exact Checked.pure _ fun h => ⟨hx h, hy h⟩

theorem scalarMul_checked (k : Wire) (P : Word × Word) (hk : aff → Affine k)
    (hP : aff → PointAffine P) :
    Checked aff (scalarMul k P) (fun R => Affine R.1 ∧ Affine R.2) := by
  unfold scalarMul
  apply Checked.bind (bits_checked _ hk)
  intro bits hbits
  have hb : ∀ i ∈ bits.toList.reverse, aff → Affine i := by
    intro i hi h
    rw [List.mem_reverse, Vector.mem_toList_iff, Vector.mem_iff_getElem] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hbits h j hj
  apply Checked.bind (Checked.foldM (p := PointAffine) _ _ _
    (fun _ => ⟨constWord_affine _, constWord_affine _⟩)
    (fun v hv i hi => step_checked P v i hP hv (hb i hi)))
  intro R hR
  exact Checked.pure _ fun h => ⟨pack_affine _ (hR h).1, pack_affine _ (hR h).2⟩

end Shape
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
