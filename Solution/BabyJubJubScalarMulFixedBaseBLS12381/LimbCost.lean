import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
import Challenge.Utils.CostR1CS

/-! Host-polymorphic costs for the upstream limb gadgets. The counting
arguments follow `Solution.Bls12381G1ScalarMul.Cost`, whose exported lemmas
specialize the host to the BN254 scalar field. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.LimbCost

open Challenge.CostR1CS

variable {p m : Nat} [Fact p.Prime] [Fact (p > 2)]

omit [Fact (p > 2)] in
theorem CostIs.witnessProgramVec (m : ℕ)
    (prog : Witgen.M (F p) (Witgen.VExpr (F p) m)) :
    CostIs (witnessVectorProgram m prog) ⟨m, 0⟩ := by
  intro n; rfl

omit [Fact (p > 2)] in
theorem CostIs.subcircuitWithAssertion {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {circuit : GeneralFormalCircuit (F p) Input Output}
    {b : Var Input (F p)} {K : Count}
    (h : ∀ n, operationCount ((circuit.main b).operations n) = K) :
    CostIs (subcircuitWithAssertion circuit b) K := by
  intro n
  show operationCount [Operation.subcircuit (circuit.toSubcircuit n b)] = K
  have hz : operationCount [Operation.subcircuit (circuit.toSubcircuit n b)]
      = nestedCount (circuit.toSubcircuit n b).ops := by
    show nestedCount _ + operationCount ([] : Operations (F p)) = nestedCount _
    rw [show operationCount ([] : Operations (F p)) = Count.zero from rfl, Count.add_zero]
  rw [hz]
  show nestedCount (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩) = K
  rw [show nestedCount (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩)
        = nestedListCount ((circuit.main b).operations n).toNested from rfl,
      Lemmas.operationCount_toNested]
  exact h n

omit [Fact (p > 2)] in
theorem costIs_toBits (n : ℕ) (x : Expression (F p)) :
    CostIs (Gadgets.ToBits.main n x) ⟨n, n + 1⟩ := by
  unfold Gadgets.ToBits.main
  have hcount : (⟨n, 0⟩ + (⟨n * 0, n * 1⟩ + (⟨0, 1⟩ + Count.zero)) : Count) = ⟨n, n + 1⟩ := by
    show (⟨_, _⟩ : Count) = _; congr 1; simp [Count.zero]
  rw [← hcount]
  refine CostIs.bind (CostIs.witnessVector (F := F p) n _) fun bits => ?_
  refine CostIs.bind
    (show CostIs (Circuit.forEach bits (fun input => assertion assertBool input) _) ⟨n * 0, n * 1⟩ from
      CostIs.forEach fun a m =>
        (CostIs.assertion (circuit := assertBool) (b := a) (K := ⟨0, 1⟩) (fun k => rfl)) m) fun _ => ?_
  refine CostIs.bind
    (show CostIs (x === Utils.Bits.fieldFromBitsExpr bits) ⟨0, 1⟩ from ?_) fun _ => CostIs.pure _
  show CostIs (Expression.assertEquals x (Utils.Bits.fieldFromBitsExpr bits)) ⟨0, 1⟩
  unfold Expression.assertEquals
  let _ : ProvableType (ProvablePair field field) := ProvablePair.instance
  refine CostIs.assertion (K := ⟨0, 1⟩) fun m => ?_
  show operationCount ((Gadgets.Equality.main (M := field) (x, Utils.Bits.fieldFromBitsExpr bits)).operations m) = _
  unfold Gadgets.Equality.main
  simpa using (CostIs.forEach (m := 1) (fun a k => CostIs.assertZero _ k) m)

omit [Fact (p > 2)] in
theorem costIs_toBits_sub (n : ℕ) (hn : (2 : ℕ) ^ n < p) (x : Expression (F p)) :
    CostIs (Gadgets.ToBits.toBits n hn x) ⟨n, n + 1⟩ :=
  CostIs.subcircuitWithAssertion (fun m => costIs_toBits n x m)

omit [Fact (p > 2)] in
theorem costIs_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p) (x : Expression (F p)) :
    CostIs ((Gadgets.ToBits.rangeCheck n hn).main x) ⟨n, n + 1⟩ := by
  show CostIs (Gadgets.ToBits.toBits n hn x >>= fun _ => pure ()) ⟨n, n + 1⟩
  have := CostIs.bind (costIs_toBits_sub n hn x) (fun _ => CostIs.pure ())
  simpa [Count.add_zero] using this

omit [Fact (p > 2)] in
theorem costIs_assertion_rangeCheck (n : ℕ) (hn : (2 : ℕ) ^ n < p)
    (x : Expression (F p)) :
    CostIs (assertion (Gadgets.ToBits.rangeCheck n hn) x) ⟨n, n + 1⟩ :=
  CostIs.assertion (fun m => costIs_rangeCheck n hn x m)

theorem costIs_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) :
    CostIs (Normalize.main P x) ⟨m * P.B, m * (P.B + 1)⟩ := by
  unfold Normalize.main
  exact CostIs.forEach (fun a n => costIs_assertion_rangeCheck P.B P.hB a n)

theorem costIs_assertion_normalize (P : BigIntParams p m)
    (x : Var (BigInt m) (F p)) :
    CostIs (assertion (Normalize.circuit P) x) ⟨m * P.B, m * (P.B + 1)⟩ :=
  CostIs.assertion (fun n => costIs_normalize P x n)

theorem costIs_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p)) :
    CostIs (LessThan.main P input)
      ⟨m + m * P.B + m, m * (P.B + 1) + m + m + 1⟩ := by
  have hne : ¬ (m = 0) := NeZero.ne m
  rw [show (⟨m + m * P.B + m, m * (P.B + 1) + m + m + 1⟩ : Count)
        = ⟨m, 0⟩ + (⟨m * P.B, m * (P.B + 1)⟩ + (⟨m, 0⟩ +
            (⟨m * 0, m * 1⟩ + (⟨m * 0, m * 1⟩ + (⟨0, 1⟩ + Count.zero))))) from by
      simp only [Count.zero]; congr 1 <;> simp only [Count.add_allocations, Count.add_constraints] <;> ring]
  unfold LessThan.main
  refine CostIs.bind (CostIs.witnessProgramVec m _) fun d => ?_
  refine CostIs.bind (costIs_assertion_normalize P _) fun _ => ?_
  refine CostIs.bind (CostIs.witnessProgramVec m _) fun carry => ?_
  refine CostIs.bind (CostIs.forEach fun a n => CostIs.assertZero _ n) fun _ => ?_
  refine CostIs.bind (CostIs.forEach fun a n => CostIs.assertZero _ n) fun _ => ?_
  rw [dif_neg hne]
  exact CostIs.bind (CostIs.assertZero _) fun _ => CostIs.pure _

theorem costIs_assertion_lessThan (P : BigIntParams p m) [NeZero m]
    (input : Var (LessThan.Inputs m) (F p)) :
    CostIs (assertion (LessThan.circuit P) input)
      ⟨m + m * P.B + m, m * (P.B + 1) + m + m + 1⟩ :=
  CostIs.assertion (fun n => costIs_lessThan P input n)

theorem costIs_eqViaCarries (P : BigIntParams p m) [NeZero m]
    (input : Var (EqViaCarries.Inputs m) (F p)) :
    CostIs (EqViaCarries.main P input)
      ⟨(2 * m - 1) + (2 * m - 1) * P.W, (2 * m - 1) * (P.W + 1) + (2 * m - 1) + 1⟩ := by
  have hM : 0 < 2 * m - 1 := by have := Nat.pos_of_neZero m; omega
  have hne : ¬ (2 * m - 1 = 0) := by omega
  rw [show (⟨(2 * m - 1) + (2 * m - 1) * P.W, (2 * m - 1) * (P.W + 1) + (2 * m - 1) + 1⟩ : Count)
        = ⟨2 * m - 1, 0⟩ + (⟨(2 * m - 1) * P.W, (2 * m - 1) * (P.W + 1)⟩ +
            (⟨(2 * m - 1) * 0, (2 * m - 1) * 1⟩ + (⟨0, 1⟩ + Count.zero))) from by
      simp only [Count.zero]
      congr 1; simp only [Count.add_constraints]; ring]
  unfold EqViaCarries.main
  refine CostIs.bind (CostIs.witnessProgramVec (2 * m - 1) _) fun carry => ?_
  refine CostIs.bind (CostIs.forEach fun a n => costIs_assertion_rangeCheck P.W P.hW a n) fun _ => ?_
  refine CostIs.bind (CostIs.forEach fun a n => CostIs.assertZero _ n) fun _ => ?_
  rw [dif_neg hne]
  exact CostIs.bind (CostIs.assertZero _) fun _ => CostIs.pure _

theorem costIs_assertion_eqViaCarries (P : BigIntParams p m)
    [NeZero m] (input : Var (EqViaCarries.Inputs m) (F p)) :
    CostIs (assertion (EqViaCarries.circuit P) input)
      ⟨(2 * m - 1) + (2 * m - 1) * P.W, (2 * m - 1) * (P.W + 1) + (2 * m - 1) + 1⟩ :=
  CostIs.assertion (fun n => costIs_eqViaCarries P input n)

omit [Fact (p > 2)] in
theorem costIs_witnessedMul [NeZero m] (a b : Var (BigInt m) (F p)) :
    CostIs (MulMod.witnessedMul a b) ⟨m * m, m * m⟩ := by
  rw [show (⟨m * m, m * m⟩ : Count)
        = ⟨m * m, 0⟩ + (⟨m * m * 0, m * m * 1⟩ + Count.zero) from by
      simp only [Count.zero]; congr 1
      simp only [Count.add_constraints]; ring]
  unfold MulMod.witnessedMul
  refine CostIs.bind (CostIs.witnessVector (m * m) _) fun pp => ?_
  refine CostIs.bind (CostIs.forEach fun a k => CostIs.assertZero _ k) fun _ => ?_
  exact CostIs.pure _

def mulModCount (m B W : ℕ) : Count :=
  ⟨m, 0⟩ + (⟨m, 0⟩ + (⟨m * B, m * (B + 1)⟩ + (⟨m * B, m * (B + 1)⟩ +
    (⟨m * m, m * m⟩ + (⟨m * m, m * m⟩ +
    (⟨(2 * m - 1) + (2 * m - 1) * W, (2 * m - 1) * (W + 1) + (2 * m - 1) + 1⟩ +
      (⟨m + m * B + m, m * (B + 1) + m + m + 1⟩ + Count.zero)))))))

theorem costIs_mulMod (P : BigIntParams p m) [NeZero m]
    (input : Var (MulMod.Inputs m) (F p)) :
    CostIs (MulMod.main P input) (mulModCount m P.B P.W) := by
  unfold MulMod.main mulModCount
  refine CostIs.bind (CostIs.witnessProgramVec m _) fun q => ?_
  refine CostIs.bind (CostIs.witnessProgramVec m _) fun r => ?_
  refine CostIs.bind (costIs_assertion_normalize P _) fun _ => ?_
  refine CostIs.bind (costIs_assertion_normalize P _) fun _ => ?_
  refine CostIs.bind (costIs_witnessedMul _ _) fun Pc => ?_
  refine CostIs.bind (costIs_witnessedMul _ _) fun Sqn => ?_
  refine CostIs.bind (costIs_assertion_eqViaCarries P _) fun _ => ?_
  refine CostIs.bind (costIs_assertion_lessThan P _) fun _ => ?_
  exact CostIs.pure _

theorem costIs_sub_mulMod (P : BigIntParams p m) [NeZero m]
    (b : Var (MulMod.Inputs m) (F p)) :
    CostIs (subcircuit (MulMod.circuit P) b) (mulModCount m P.B P.W) :=
  CostIs.subcircuit (fun n => costIs_mulMod P b n)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.LimbCost
