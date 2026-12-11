import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MulMod
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-! Rank-one shape and structured witness certificates for the BigInt primitives,
generalized from the scalar multiplication reference to arbitrary prime host fields. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape

open Challenge.CostR1CS Challenge.WitgenIR

variable {p m : Nat} [Fact p.Prime] [Fact (p > 2)]

attribute [local irreducible] operationsUseIR flatOperationsUseIR IsIR

omit [Fact (p > 2)] in
theorem IsR1CSCirc.witnessProgramVec (m : ℕ)
    (prog : Witgen.M (F p) (Witgen.VExpr (F p) m)) :
    IsR1CSCirc (witnessVectorProgram m prog) := by
  intro n; trivial

omit [Fact (p > 2)] in
theorem affineW_witnessProgramVec {m : ℕ}
    (prog : Witgen.M (F p) (Witgen.VExpr (F p) m)) (n : ℕ) :
    AffineW ((witnessVectorProgram m prog).output n) := by
  rw [show ((witnessVectorProgram m prog).output n)
        = varFromOffset (fields m) n from rfl]
  exact affineW_varFromOffset _ _

omit [Fact (p > 2)] in
theorem IsR1CSCirc.subcircuitWithAssertion {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {circuit : GeneralFormalCircuit (F p) Input Output}
    {b : Var Input (F p)}
    (h : ∀ n, operationsIsR1CS ((circuit.main b).operations n)) :
    IsR1CSCirc (subcircuitWithAssertion circuit b) := by
  intro n
  show operationsIsR1CS [Operation.subcircuit (circuit.toSubcircuit n b)]
  refine ⟨?_, trivial⟩
  show flatOperationsIsR1CS (circuit.toSubcircuit n b).ops.toFlat
  have hofl : (circuit.toSubcircuit n b).ops.toFlat = ((circuit.main b).operations n).toFlat := by
    show (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩).toFlat = _
    rw [Operations.toNested_toFlat]
  rw [hofl]
  exact (Lemmas.operationsIsR1CS_iff_toFlat _).mp (h n)

omit [Fact (p > 2)] in
theorem IsR1CSCirc.forEach_mem {α : Type} {m : ℕ} [Inhabited α] {xs : Vector α m}
    {body : α → Circuit (F p) Unit}
    {constant : Circuit.ConstantLength body}
    (h : ∀ (i : Fin m) n, operationsIsR1CS ((body xs[i.val]).operations n)) :
    IsR1CSCirc (Circuit.forEach xs body constant) := by
  intro n
  rw [Circuit.forEach.operations_eq]
  exact operationsIsR1CS_flatten_ofFn _ (fun i => h i _)

omit [Fact (p > 2)] in
theorem affine_fieldFromBitsExpr {n : ℕ} (bits : Var (fields n) (F p))
    (h : AffineW bits) : Affine (Utils.Bits.fieldFromBitsExpr bits) := by
  unfold Utils.Bits.fieldFromBitsExpr
  apply affine_finFoldl'
  · exact Affine.zero
  · intro acc i hacc
    exact Affine.add hacc (Affine.mul_fconst _ (h i.val i.isLt))

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

omit [Fact (p > 2)] in
theorem isR1CS_toBits (n : ℕ) (x : Expression (F p)) (hx : Affine x) :
    IsR1CSCirc (Gadgets.ToBits.main n x) := by
  unfold Gadgets.ToBits.main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessVector n _) fun w => ?_
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun i k => ?_
    refine (IsR1CSCirc.assertion (circuit := assertBool) fun j => ?_) k
    refine IsR1CSCirc.assertZero ?_ j
    show isR1CSRow (_ * (_ - 1))
    exact isR1CSRow_mul (affineW_witnessVector_output n _ w i.val i.isLt)
      (Affine.sub (affineW_witnessVector_output n _ w i.val i.isLt) (Affine.const 1))
  · show IsR1CSCirc (x === Utils.Bits.fieldFromBitsExpr _)
    show IsR1CSCirc (Expression.assertEquals x (Utils.Bits.fieldFromBitsExpr _))
    unfold Expression.assertEquals
    let instPair : ProvableType (ProvablePair field field) := ProvablePair.instance
    refine IsR1CSCirc.assertion (circuit := Gadgets.Equality.circuit field) fun k => ?_
    show operationsIsR1CS ((Gadgets.Equality.main (M := field)
      (x, Utils.Bits.fieldFromBitsExpr ((witnessVector n _).output w))).operations k)
    unfold Gadgets.Equality.main
    refine (IsR1CSCirc.forEach_mem (α := Expression (F p)) (m := 1) fun i j => ?_) k
    refine IsR1CSCirc.assertZero ?_ j
    simp only [circuit_norm, Vector.getElem_map, Vector.getElem_zip]
    exact isR1CSRow_of_affine (Affine.sub hx
      (affine_fieldFromBitsExpr (Vector.mapRange n fun i => Expression.var { index := w + i })
        (affineW_mapRange_var _)))

omit [Fact (p > 2)] in
theorem isR1CS_toBits_sub (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) (hx : Affine x) :
    IsR1CSCirc (Gadgets.ToBits.toBits n hn x) :=
  IsR1CSCirc.subcircuitWithAssertion (fun m => isR1CS_toBits n x hx m)

omit [Fact (p > 2)] in
theorem isR1CS_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) (hx : Affine x) :
    IsR1CSCirc ((Gadgets.ToBits.rangeCheck n hn).main x) := by
  show IsR1CSCirc (Gadgets.ToBits.toBits n hn x >>= fun _ => pure ())
  exact IsR1CSCirc.bind (isR1CS_toBits_sub n hn x hx) (fun _ => IsR1CSCirc.pure ())

omit [Fact (p > 2)] in
theorem isR1CS_assertion_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) (hx : Affine x) :
    IsR1CSCirc (assertion (Gadgets.ToBits.rangeCheck n hn) x) :=
  IsR1CSCirc.assertion (fun m => isR1CS_rangeCheck n hn x hx m)

theorem isR1CS_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) (hx : AffineW x) :
    IsR1CSCirc (Normalize.main P x) := by
  unfold Normalize.main
  exact IsR1CSCirc.forEach_mem (α := Expression (F p))
    fun i n => isR1CS_assertion_rangeCheck P.B P.hB x[i.val] (hx i.val i.isLt) n

theorem isR1CS_assertion_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) (hx : AffineW x) :
    IsR1CSCirc (assertion (Normalize.circuit P) x) :=
  IsR1CSCirc.assertion (fun n => isR1CS_normalize P x hx n)

omit [Fact (p > 2)] in
theorem affineW_provableWitness_bigInt {k : ℕ} (out : Witgen.VExpr (F p) k) (nd : ℕ) :
    AffineW ((Circuit.witnessVector k out).output nd : Var (BigInt k) (F p)) :=
  affineW_witnessVector_output k out nd

theorem isR1CS_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p))
    (hl : AffineW input.lhs) (hr : AffineW input.rhs) :
    IsR1CSCirc (LessThan.main P input) := by
  have hne : ¬ (m = 0) := NeZero.ne m
  unfold LessThan.main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessProgramVec _ _) fun nd => ?_
  refine IsR1CSCirc.bind (isR1CS_assertion_normalize P _ (affineW_witnessProgramVec _ nd))
    fun _ => ?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessProgramVec m _) fun nc => ?_
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · -- boolean forEach: each `c * (c - 1)` is a single row
    refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun i k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    exact isR1CSRow_mul (affineW_witnessProgramVec _ _ i.val i.isLt)
      (Affine.sub (affineW_witnessProgramVec _ _ i.val i.isLt) (Affine.const 1))
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · -- linear forEach: each constraint is affine
    refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun i k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    rw [Vector.getElem_mapFinRange]
    refine isR1CSRow_of_affine ?_
    refine Affine.sub (Affine.sub (Affine.add (Affine.add (Affine.add
      (hl i.val i.isLt) (affineW_witnessProgramVec _ nd i.val i.isLt)) ?_) ?_)
      (hr i.val i.isLt))
      (Affine.mul_fconst _ (affineW_witnessProgramVec _ _ i.val i.isLt))
    · split
      · exact Affine.zero
      · exact affineW_witnessProgramVec _ _ _ (by omega)
    · split
      · exact Affine.const 1
      · exact Affine.zero
  rw [dif_neg hne]
  refine IsR1CSCirc.bind (IsR1CSCirc.assertZero
    (isR1CSRow_of_affine (affineW_witnessProgramVec _ _ (m - 1) (by omega))))
    fun _ => IsR1CSCirc.pure _

theorem isR1CS_assertion_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p))
    (hl : AffineW input.lhs) (hr : AffineW input.rhs) :
    IsR1CSCirc (assertion (LessThan.circuit P) input) :=
  IsR1CSCirc.assertion (fun n => isR1CS_lessThan P input hl hr n)

theorem isR1CS_eqViaCarries (P : BigIntParams p m) [NeZero m]
    (input : Var (EqViaCarries.Inputs m) (F p))
    (hl : AffineW input.lhs) (hr : AffineW input.rhs) :
    IsR1CSCirc (EqViaCarries.main P input) := by
  have hM : 0 < 2 * m - 1 := by have := Nat.pos_of_neZero m; omega
  have hne : ¬ (2 * m - 1 = 0) := by omega
  unfold EqViaCarries.main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessProgramVec (2 * m - 1) _) fun nc => ?_
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · -- range-check each carry: `W`-bit, R1CS since carry entries are affine
    refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun i k => ?_
    exact isR1CS_assertion_rangeCheck P.W P.hW _
      (affineW_witnessProgramVec _ _ i.val i.isLt) k
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · -- per-index linear constraint is affine
    refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun i k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    rw [Vector.getElem_mapFinRange]
    refine isR1CSRow_of_affine ?_
    refine Affine.sub (Affine.sub (Affine.add (hl i.val i.isLt) ?_) (hr i.val i.isLt))
      (Affine.mul_fconst _ (Affine.sub (affineW_witnessProgramVec _ _ i.val i.isLt)
        (Affine.const _)))
    · split
      · exact Affine.zero
      · exact Affine.sub (affineW_witnessProgramVec _ _ _ (by omega)) (Affine.const _)
  rw [dif_neg hne]
  refine IsR1CSCirc.bind (IsR1CSCirc.assertZero
    (isR1CSRow_of_affine (Affine.sub
      (affineW_witnessProgramVec _ _ (2 * m - 1 - 1) (by omega)) (Affine.const _))))
    fun _ => IsR1CSCirc.pure _

theorem isR1CS_assertion_eqViaCarries (P : BigIntParams p m)
    [NeZero m] (input : Var (EqViaCarries.Inputs m) (F p))
    (hl : AffineW input.lhs) (hr : AffineW input.rhs) :
    IsR1CSCirc (assertion (EqViaCarries.circuit P) input) :=
  IsR1CSCirc.assertion (fun n => isR1CS_eqViaCarries P input hl hr n)

omit [Fact (p > 2)] in
theorem isR1CSRow_mul_sub {A B C : Expression (F p)}
    (hA : Affine A) (hB : Affine B) (hC : Affine C) : isR1CSRow (A * B - C) := by
  rcases r1csProducts_mul_affine hA hB with h | h
  · exact isR1CSRow_of_r1csProducts (k := 0)
      (by show r1csProducts (A * B + -C) = some 0
          rw [r1csProducts_add, r1csProducts_neg, r1csProducts_of_affine hC, h]) (by omega)
  · exact isR1CSRow_of_r1csProducts (k := 1)
      (by show r1csProducts (A * B + -C) = some 1
          rw [r1csProducts_add, r1csProducts_neg, r1csProducts_of_affine hC, h]) (by omega)

omit [Fact (p > 2)] in
theorem affineW_bigIntMulVars [NeZero m] (pp : Vector (Expression (F p)) (m * m))
    (hpp : ∀ t (ht : t < m * m), Affine pp[t]) :
    AffineW (bigIntMulVars pp) := by
  intro k hk
  simp only [bigIntMulVars]
  rw [Vector.getElem_mapFinRange, vector_foldl_finRange]
  refine affine_finFoldl' _ _ Affine.zero fun acc i hacc => ?_
  split
  · exact Affine.add hacc (hpp _ _)
  · exact hacc

omit [Fact (p > 2)] in
theorem affineW_witnessedMul_output [NeZero m] (a b : Var (BigInt m) (F p)) (off : ℕ) :
    AffineW ((MulMod.witnessedMul a b).output off) := by
  rw [show (MulMod.witnessedMul a b).output off
        = bigIntMulVars (Vector.mapRange (m * m) fun i => var (F := F p) { index := off + i })
      from MulMod.witnessedMul_output off a b]
  refine affineW_bigIntMulVars _ fun t ht => ?_
  rw [Vector.getElem_mapRange]; exact Affine.var _

omit [Fact (p > 2)] in
theorem isR1CS_witnessedMul [NeZero m] (a b : Var (BigInt m) (F p))
    (ha : AffineW a) (hb : AffineW b) :
    IsR1CSCirc (MulMod.witnessedMul a b) := by
  unfold MulMod.witnessedMul
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessVector (m * m) _) fun npp => ?_
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · refine IsR1CSCirc.forEach_mem (α := Expression (F p)) fun t k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    rw [Vector.getElem_mapFinRange]
    exact isR1CSRow_mul_sub (ha _ (Nat.div_lt_of_lt_mul t.isLt))
      (hb _ (Nat.mod_lt _ (Nat.pos_of_neZero m)))
      (affineW_provableWitness_bigInt (k := m * m) _ npp t.val t.isLt)
  exact IsR1CSCirc.pure _

theorem isR1CS_mulMod (P : BigIntParams p m) [NeZero m]
    (input : Var (MulMod.Inputs m) (F p))
    (ha : AffineW input.a) (hb : AffineW input.b) (hn : AffineW input.modulus) :
    IsR1CSCirc (MulMod.main P input) := by
  unfold MulMod.main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessProgramVec _ _) fun nq => ?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessProgramVec _ _) fun nr => ?_
  refine IsR1CSCirc.bind
    (isR1CS_assertion_normalize P _ (affineW_witnessProgramVec _ nq)) fun _ => ?_
  refine IsR1CSCirc.bind
    (isR1CS_assertion_normalize P _ (affineW_witnessProgramVec _ nr)) fun _ => ?_
  -- witness the two product matrices: `a·b` and `q·n` (each `m·m` rank-1 rows)
  refine IsR1CSCirc.bind_out (isR1CS_witnessedMul _ _ ha hb) fun nPc => ?_
  refine IsR1CSCirc.bind_out
    (isR1CS_witnessedMul _ _ (affineW_witnessProgramVec _ nq) hn) fun nSqn => ?_
  -- EqViaCarries on the affine coefficient vectors `Pc = bigIntMulVars (a·b)` and
  -- `S = bigIntMulVars (q·n) + r` (both linear forms over witnessed cells).
  refine IsR1CSCirc.bind (isR1CS_assertion_eqViaCarries P _ ?_ ?_) fun _ => ?_
  · -- `Pc` is the affine output of `witnessedMul a b`
    exact affineW_witnessedMul_output _ _ _
  · -- `S[i] = Sqn[i] (+ r[i])` is affine: a sum of affine witnessed forms
    intro i hi
    rw [Vector.getElem_mapFinRange]
    split
    · exact Affine.add (affineW_witnessedMul_output _ _ _ i hi)
        (affineW_witnessProgramVec _ nr i (by assumption))
    · exact affineW_witnessedMul_output _ _ _ i hi
  refine IsR1CSCirc.bind ?_ fun _ => ?_
  · -- LessThan {r, n}: r is the witnessed remainder (affine), n is affine
    refine isR1CS_assertion_lessThan P _ ?_ hn
    intro i hi
    change Affine (varFromOffset (BigInt m) nr : Var (BigInt m) (F p))[i]
    exact affineW_varFromOffset _ _ i hi
  exact IsR1CSCirc.pure _

theorem isR1CS_sub_mulMod (P : BigIntParams p m) [NeZero m]
    (b : Var (MulMod.Inputs m) (F p))
    (ha : AffineW b.a) (hb : AffineW b.b) (hn : AffineW b.modulus) :
    IsR1CSCirc (subcircuit (MulMod.circuit P) b) :=
  IsR1CSCirc.subcircuit (fun n => isR1CS_mulMod P b ha hb hn n)

theorem affineW_sub_mulMod (P : BigIntParams p m) [NeZero m]
    (b : Var (MulMod.Inputs m) (F p)) (n : ℕ) :
    AffineW ((subcircuit (MulMod.circuit P) b).output n) := by
  have h : (subcircuit (MulMod.circuit P) b).output n = varFromOffset (BigInt m) (n + m) := by
    simp only [circuit_norm, subcircuit, MulMod.circuit, MulMod.elaborated]
  rw [h]
  exact affineW_varFromOffset _ _

omit [Fact (p > 2)] in
theorem isR1CS_assertEqField {x y : Expression (F p)}
    (h : isR1CSRow (x - y)) : IsR1CSCirc (x === y) := by
  show IsR1CSCirc (Expression.assertEquals x y)
  unfold Expression.assertEquals
  let instPair : ProvableType (ProvablePair field field) := ProvablePair.instance
  refine IsR1CSCirc.assertion (circuit := Gadgets.Equality.circuit field) fun k => ?_
  show operationsIsR1CS ((Gadgets.Equality.main (M := field) (x, y)).operations k)
  unfold Gadgets.Equality.main
  refine (IsR1CSCirc.forEach_mem (α := Expression (F p)) (m := 1) fun i j => ?_) k
  refine IsR1CSCirc.assertZero ?_ j
  simp only [circuit_norm, Vector.getElem_map, Vector.getElem_zip]
  exact h

omit [Fact (p > 2)] in
theorem usesIR_assertEqField (x y : Expression (F p)) :
    UsesIRCirc (x === y) := by
  show UsesIRCirc (Expression.assertEquals x y)
  unfold Expression.assertEquals
  let instPair : ProvableType (ProvablePair field field) := ProvablePair.instance
  refine UsesIRCirc.assertion (circuit := Gadgets.Equality.circuit field) fun k => ?_
  show operationsUseIR ((Gadgets.Equality.main (M := field) (x, y)).operations k)
  unfold Gadgets.Equality.main
  exact (UsesIRCirc.forEach (α := Expression (F p)) fun a j =>
    UsesIRCirc.assertZero _ j) k

omit [Fact (p > 2)] in
theorem usesIR_toBits (n : ℕ) (x : Expression (F p)) :
    UsesIRCirc (Gadgets.ToBits.main n x) := by
  unfold Gadgets.ToBits.main
  refine UsesIRCirc.bind (UsesIRCirc.witnessVector n _) fun w => ?_
  refine UsesIRCirc.bind (UsesIRCirc.forEach fun a k =>
    (UsesIRCirc.assertion (circuit := assertBool) (b := a)
      fun j => UsesIRCirc.assertZero _ j) k) fun _ => ?_
  exact UsesIRCirc.bind (usesIR_assertEqField _ _) fun _ => UsesIRCirc.pure _

omit [Fact (p > 2)] in
theorem usesIR_toBits_sub (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) :
    UsesIRCirc (Gadgets.ToBits.toBits n hn x) :=
  UsesIRCirc.subcircuitWithAssertion (fun m => usesIR_toBits n x m)

omit [Fact (p > 2)] in
theorem usesIR_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) :
    UsesIRCirc ((Gadgets.ToBits.rangeCheck n hn).main x) := by
  show UsesIRCirc (Gadgets.ToBits.toBits n hn x >>= fun _ => pure ())
  exact UsesIRCirc.bind (usesIR_toBits_sub n hn x) (fun _ => UsesIRCirc.pure ())

omit [Fact (p > 2)] in
theorem usesIR_assertion_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) :
    UsesIRCirc (assertion (Gadgets.ToBits.rangeCheck n hn) x) :=
  UsesIRCirc.assertion (fun m => usesIR_rangeCheck n hn x m)

theorem usesIR_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) : UsesIRCirc (Normalize.main P x) := by
  unfold Normalize.main
  exact UsesIRCirc.forEach fun a n => usesIR_assertion_rangeCheck P.B P.hB a n

theorem usesIR_assertion_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) :
    UsesIRCirc (assertion (Normalize.circuit P) x) :=
  UsesIRCirc.assertion (fun n => usesIR_normalize P x n)

theorem usesIR_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p)) :
    UsesIRCirc (LessThan.main P input) := by
  have hne : ¬ (m = 0) := NeZero.ne m
  unfold LessThan.main
  refine UsesIRCirc.bind (UsesIRCirc.witnessVectorProgram m _) fun d => ?_
  refine UsesIRCirc.bind (usesIR_assertion_normalize P _) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.witnessVectorProgram m _) fun carry => ?_
  refine UsesIRCirc.bind (UsesIRCirc.forEach fun a k => UsesIRCirc.assertZero _ k) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.forEach fun a k => UsesIRCirc.assertZero _ k) fun _ => ?_
  rw [dif_neg hne]
  exact UsesIRCirc.bind (UsesIRCirc.assertZero _) fun _ => UsesIRCirc.pure _

theorem usesIR_assertion_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p)) :
    UsesIRCirc (assertion (LessThan.circuit P) input) :=
  UsesIRCirc.assertion (fun n => usesIR_lessThan P input n)

theorem usesIR_eqViaCarries (P : BigIntParams p m) [NeZero m]
    (input : Var (EqViaCarries.Inputs m) (F p)) :
    UsesIRCirc (EqViaCarries.main P input) := by
  have hM : 0 < 2 * m - 1 := by have := Nat.pos_of_neZero m; omega
  have hne : ¬ (2 * m - 1 = 0) := by omega
  unfold EqViaCarries.main
  refine UsesIRCirc.bind (UsesIRCirc.witnessVectorProgram (2 * m - 1) _) fun carry => ?_
  refine UsesIRCirc.bind
    (UsesIRCirc.forEach fun a k => usesIR_assertion_rangeCheck P.W P.hW a k) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.forEach fun a k => UsesIRCirc.assertZero _ k) fun _ => ?_
  rw [dif_neg hne]
  exact UsesIRCirc.bind (UsesIRCirc.assertZero _) fun _ => UsesIRCirc.pure _

theorem usesIR_assertion_eqViaCarries (P : BigIntParams p m) [NeZero m]
    (input : Var (EqViaCarries.Inputs m) (F p)) :
    UsesIRCirc (assertion (EqViaCarries.circuit P) input) :=
  UsesIRCirc.assertion (fun n => usesIR_eqViaCarries P input n)

omit [Fact (p > 2)] in
theorem usesIR_witnessedMul [NeZero m] (a b : Var (BigInt m) (F p)) :
    UsesIRCirc (MulMod.witnessedMul a b) := by
  unfold MulMod.witnessedMul
  refine UsesIRCirc.bind (UsesIRCirc.witnessVector (m * m) _) fun pp => ?_
  refine UsesIRCirc.bind (UsesIRCirc.forEach fun a k => UsesIRCirc.assertZero _ k) fun _ => ?_
  exact UsesIRCirc.pure _

theorem usesIR_mulMod (P : BigIntParams p m) [NeZero m]
    (input : Var (MulMod.Inputs m) (F p)) :
    UsesIRCirc (MulMod.main P input) := by
  unfold MulMod.main
  refine UsesIRCirc.bind (UsesIRCirc.witnessVectorProgram m _) fun q => ?_
  refine UsesIRCirc.bind (UsesIRCirc.witnessVectorProgram m _) fun r => ?_
  refine UsesIRCirc.bind (usesIR_assertion_normalize P _) fun _ => ?_
  refine UsesIRCirc.bind (usesIR_assertion_normalize P _) fun _ => ?_
  refine UsesIRCirc.bind (usesIR_witnessedMul _ _) fun Pc => ?_
  refine UsesIRCirc.bind (usesIR_witnessedMul _ _) fun Sqn => ?_
  refine UsesIRCirc.bind (usesIR_assertion_eqViaCarries P _) fun _ => ?_
  refine UsesIRCirc.bind (usesIR_assertion_lessThan P _) fun _ => ?_
  exact UsesIRCirc.pure _

theorem usesIR_sub_mulMod (P : BigIntParams p m) [NeZero m]
    (b : Var (MulMod.Inputs m) (F p)) :
    UsesIRCirc (subcircuit (MulMod.circuit P) b) :=
  UsesIRCirc.subcircuit (fun n => usesIR_mulMod P b n)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
