import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

variable {α β : Type}

/-- Every satisfying assignment gives the stated output and satisfies the circuit's requirements. -/
def soundJudge (env : Environment Host) (c : Circuit Host α) (p : α → Prop) :=
  ∀ n, ConstraintsHold.Soundness env (c.operations n) → p (c.output n) ∧ Operations.Requirements env (c.operations n)

/-- Honest structured witnesses give the stated output and satisfy the constraints. -/
def completeJudge (env : ProverEnvironment Host) (c : Circuit Host α) (p : α → Prop) :=
  ∀ n, env.UsesLocalWitnessesCompleteness n (c.operations n) →
    p (c.output n) ∧ ConstraintsHold.Completeness env (c.operations n)

theorem soundJudge.pure {env : Environment Host} (a : α) {p : α → Prop} (h : p a) :
    soundJudge env (pure a) p := fun _ _ => ⟨h, trivial⟩

theorem completeJudge.pure {env : ProverEnvironment Host} (a : α) {p : α → Prop} (h : p a) :
    completeJudge env (pure a) p := fun _ _ => ⟨h, trivial⟩

theorem soundJudge.bind {env : Environment Host} {c : Circuit Host α} {f : α → Circuit Host β}
    {p : α → Prop} {q : β → Prop} (hc : soundJudge env c p) (hf : ∀ a, p a → soundJudge env (f a) q) :
    soundJudge env (c >>= f) q := by
  intro n holds
  obtain ⟨h₁,h₂⟩ := Circuit.bind_forAllNoOffset.mp holds
  obtain ⟨hval,hreq⟩ := hc n h₁
  obtain ⟨hout,hreq'⟩ := hf _ hval _ h₂
  exact ⟨hout, Circuit.bind_forAllNoOffset.mpr ⟨hreq,hreq'⟩⟩

theorem completeJudge.bind {env : ProverEnvironment Host} {c : Circuit Host α} {f : α → Circuit Host β}
    {p : α → Prop} {q : β → Prop} (hc : completeJudge env c p) (hf : ∀ a, p a → completeJudge env (f a) q) :
    completeJudge env (c >>= f) q := by
  intro n hw
  obtain ⟨h₁,h₂⟩ := (Circuit.ConstraintsHold.bind_usesLocalWitnesses n).mp hw
  obtain ⟨hval,hc₁⟩ := hc n h₁
  obtain ⟨hout,hc₂⟩ := hf _ hval _ h₂
  exact ⟨hout, Circuit.bind_forAllNoOffset.mpr ⟨hc₁,hc₂⟩⟩

theorem soundJudge.weaken {env : Environment Host} {c : Circuit Host α} {p q : α → Prop}
    (hc : soundJudge env c p) (h : ∀ a, p a → q a) : soundJudge env c q :=
  fun n hs => ⟨h _ (hc n hs).1, (hc n hs).2⟩

theorem completeJudge.weaken {env : ProverEnvironment Host} {c : Circuit Host α} {p q : α → Prop}
    (hc : completeJudge env c p) (h : ∀ a, p a → q a) : completeJudge env c q :=
  fun n hs => ⟨h _ (hc n hs).1, (hc n hs).2⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
