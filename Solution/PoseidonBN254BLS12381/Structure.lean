import Solution.PoseidonBN254BLS12381.Baseline
import Solution.PoseidonBN254BLS12381.BigIntShape

namespace Solution.PoseidonBN254BLS12381.Baseline
open Challenge.CostR1CS Challenge.WitgenIR
open Challenge.Instances.PoseidonBN254BLS12381.Interface
open Solution.PoseidonBN254BLS12381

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

theorem constWord_affine (k : Nat) : AffineW (constWord k) := by
  intro i hi
  change Affine ((Vector.ofFn (fun j : Fin 4 => constWire (k / 2 ^ (64 * j.val) % 2^64)))[i])
  rw [Vector.getElem_ofFn]
  exact Affine.const _

theorem pack_affine (a : Word) (h : AffineW a) : Affine (pack a) :=
  affine_finFoldl' _ _ Affine.zero fun _ i ha => ha.add ((h i i.isLt).fconst_mul _)

private theorem bits (x : Wire) (hx : aff → Affine x) :
    Checked aff (Gadgets.toBits 254 (by decide) x) AffineW where
  rank ha := BigIntShape.isR1CS_toBits_sub _ _ _ (hx ha)
  ir := BigIntShape.usesIR_toBits_sub _ _ _
  output n _ := affineW_varFromOffset 254 n

theorem unpack_checked (x : Wire) (hx : aff → Affine x) : Checked aff (unpack x) AffineW := by
  unfold unpack
  apply Checked.bind (bits x hx)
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
  apply Checked.bind (p := Affine)
    (c := Circuit.witnessField _) ⟨fun _ => IsR1CSCirc.witnessField _, UsesIRCirc.witnessField _,
      fun n _ => affine_witnessField_output _ n⟩
  intro carry hc
  have hrow := fun h => BigIntShape.isR1CSRow_mul_sub (hc h) ((hc h).sub (Affine.const 1)) Affine.zero
  apply Checked.bind (p := fun _ => True) ⟨fun h => BigIntShape.isR1CS_assertEqField (hrow h),
    BigIntShape.usesIR_assertEqField _ _, fun _ _ => trivial⟩
  intro _ _
  have hr : aff → Affine ((x+y) - carry * constWire ZkGolfPoseidon.modulus) :=
    fun h => ((hx h).add (hy h)).sub ((hc h).mul_fconst _)
  apply Checked.bind (p := Affine) (c := Circuit.witnessField _)
    ⟨fun _ => IsR1CSCirc.witnessField _, UsesIRCirc.witnessField _,
      fun n _ => affine_witnessField_output _ n⟩
  intro d hd
  have hsum := fun h => (hx h).add (hy h)
  have hlo : aff → Affine (constWire (ZkGolfPoseidon.modulus-1) - (x+y)) := fun h => (Affine.const _).sub (hsum h)
  have hhi : aff → Affine ((x+y)-constWire ZkGolfPoseidon.modulus) := fun h => (hsum h).sub (Affine.const _)
  apply Checked.bind (p := fun _ => True) ⟨fun h => BigIntShape.isR1CS_assertEqField
    (BigIntShape.isR1CSRow_mul_sub (hc h) ((hhi h).sub (hlo h)) ((hd h).sub (hlo h))),
    BigIntShape.usesIR_assertEqField _ _, fun _ _ => trivial⟩
  intro _ _
  apply Checked.bind (bits _ hd)
  intro _ _
  exact Checked.pure _ hr

theorem mulWords_checked (a b : Word) (ha : aff → AffineW a) (hb : aff → AffineW b) :
    Checked aff (mulWords a b) Affine := by
  unfold mulWords
  let input : Var (MulMod.Inputs 4) Host := ⟨a,b,constWord ZkGolfPoseidon.modulus⟩
  refine Checked.bind (c := subcircuit (MulMod.circuit params) input) (p := AffineW)
    ⟨fun h => BigIntShape.isR1CS_sub_mulMod _ _ (ha h) (hb h) (constWord_affine _),
     BigIntShape.usesIR_sub_mulMod _ _, fun n _ => BigIntShape.affineW_sub_mulMod _ _ n⟩ ?_
  exact fun v hv => Checked.pure _ fun h => pack_affine v (hv h)

private def stateAffine {A : Type} (p : A → Prop) (s : Vector A 3) : Prop :=
  ∀ i : Fin 3, p s[i]

private theorem vec3 {A : Type} {p : A → Prop} {x y z : A}
    (hx : p x) (hy : p y) (hz : p z) : stateAffine p #v[x,y,z] := by
  intro i; fin_cases i <;> assumption

theorem fifth (x : Wire) (hx : aff → Affine x) :
    Checked aff (Schedule.fifth arithmetic x) Affine :=
  Checked.bind (unpack_checked _ hx) fun _ ha => Checked.bind (mulWords_checked _ _ ha ha) fun _ h₂ =>
  Checked.bind (unpack_checked _ h₂) fun _ hb => Checked.bind (mulWords_checked _ _ hb hb) fun _ h₄ =>
  Checked.bind (unpack_checked _ h₄) fun _ hc => mulWords_checked _ _ hc ha

theorem mixColumn (s : Vector Word 3) (hs : aff → stateAffine AffineW s) (j : Fin 3) :
    Checked aff (Schedule.mixColumn arithmetic s j) Affine :=
  Checked.bind (mulWords_checked _ _ (fun h => hs h 0) (fun _ => constWord_affine _)) fun _ ha =>
  Checked.bind (mulWords_checked _ _ (fun h => hs h 1) (fun _ => constWord_affine _)) fun _ hb =>
  Checked.bind (mulWords_checked _ _ (fun h => hs h 2) (fun _ => constWord_affine _)) fun _ hc =>
  Checked.bind (add_checked _ _ ha hb) fun _ hd => add_checked _ _ hd hc

theorem mix (s : Vector Wire 3) (hs : aff → stateAffine Affine s) :
    Checked aff (Schedule.mix arithmetic s) (stateAffine Affine) :=
  Checked.bind (unpack_checked _ (fun h => hs h 0)) fun _ ha =>
  Checked.bind (unpack_checked _ (fun h => hs h 1)) fun _ hb =>
  Checked.bind (unpack_checked _ (fun h => hs h 2)) fun _ hc =>
  let hw := fun h => vec3 (ha h) (hb h) (hc h)
  Checked.bind (mixColumn _ hw 0) fun _ hx =>
  Checked.bind (mixColumn _ hw 1) fun _ hy =>
  Checked.bind (mixColumn _ hw 2) fun _ hz =>
  Checked.pure _ fun h => vec3 (hx h) (hy h) (hz h)

theorem ark (s : Vector Wire 3) (hs : aff → stateAffine Affine s) (i : Nat) :
    Checked aff (Schedule.ark arithmetic i s) (stateAffine Affine) :=
  Checked.bind (add_checked _ _ (fun h => hs h 0) (fun _ => Affine.const _)) fun _ hx =>
  Checked.bind (add_checked _ _ (fun h => hs h 1) (fun _ => Affine.const _)) fun _ hy =>
  Checked.bind (add_checked _ _ (fun h => hs h 2) (fun _ => Affine.const _)) fun _ hz =>
  Checked.pure _ fun h => vec3 (hx h) (hy h) (hz h)

theorem fullSbox (s : Vector Wire 3) (hs : aff → stateAffine Affine s) :
    Checked aff (Schedule.fullSbox arithmetic s) (stateAffine Affine) :=
  Checked.bind (fifth _ (fun h => hs h 0)) fun _ hx =>
  Checked.bind (fifth _ (fun h => hs h 1)) fun _ hy =>
  Checked.bind (fifth _ (fun h => hs h 2)) fun _ hz =>
  Checked.pure _ fun h => vec3 (hx h) (hy h) (hz h)

theorem fullRound (s : Vector Wire 3) (hs : aff → stateAffine Affine s) (i : Nat) :
    Checked aff (Schedule.fullRound arithmetic i s) (stateAffine Affine) :=
  Checked.bind (fullSbox _ hs) fun _ ha => Checked.bind (ark _ ha i) fun _ hb => mix _ hb

theorem partialRound (s : Vector Wire 3) (hs : aff → stateAffine Affine s) (i : Nat) :
    Checked aff (Schedule.partialRound arithmetic i s) (stateAffine Affine) :=
  Checked.bind (fifth _ (fun h => hs h 0)) fun _ ha =>
  Checked.bind (add_checked _ _ ha (fun _ => Affine.const _)) fun _ hb =>
  mix _ fun h => vec3 (hb h) (hs h 1) (hs h 2)

theorem Checked.foldM {p : α → Prop} (f : α → Nat → Circuit Host α) (is : List Nat) (s : α)
    (hs : aff → p s) (hf : ∀ v, (aff → p v) → ∀ i, Checked aff (f v i) p) :
    Checked aff (is.foldlM f s) p := by
  induction is generalizing s with
  | nil => exact Checked.pure _ hs
  | cons i is ih => exact Checked.bind (hf s hs i) fun v hv => ih v hv

theorem run (x y : Wire) (hx : aff → Affine x) (hy : aff → Affine y) :
    Checked aff (Schedule.run arithmetic x y) Affine :=
  Checked.bind (ark _ (fun h => vec3 (Affine.const _) (hx h) (hy h)) _) fun _ hs =>
  Checked.bind (Checked.foldM _ _ _ hs (fun _ hv _ => fullRound _ hv _)) fun _ ha =>
  Checked.bind (Checked.foldM _ _ _ ha (fun _ hv _ => partialRound _ hv _)) fun _ hb =>
  Checked.bind (Checked.foldM _ _ _ hb (fun _ hv _ => fullRound _ hv _)) fun _ hc =>
  Checked.bind (fullSbox _ hc) fun _ hd =>
  Checked.bind (unpack_checked _ (fun h => hd h 0)) fun _ he =>
  Checked.bind (unpack_checked _ (fun h => hd h 1)) fun _ hf =>
  Checked.bind (unpack_checked _ (fun h => hd h 2)) fun _ hg =>
  mixColumn _ (fun h => vec3 (he h) (hf h) (hg h)) 0

theorem mainIR : witgenIsIR main :=
  fun v => (run v.1 v.2 (aff := False) False.elim False.elim).ir

theorem mainR1CS : isR1CS main := by
  intro v hv
  have hx : Affine v.1 := hv 0 (by decide)
  have hy : Affine v.2 := hv 1 (by decide)
  have h := run v.1 v.2 (aff := True) (fun _ => hx) (fun _ => hy)
  refine ⟨h.rank trivial, ?_⟩
  intro n i hi
  have hi' : i < 1 := hi
  obtain rfl : i = 0 := by omega
  exact h.output n trivial

end Shape
end Solution.PoseidonBN254BLS12381.Baseline
