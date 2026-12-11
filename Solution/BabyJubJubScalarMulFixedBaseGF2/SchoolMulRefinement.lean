import Solution.BabyJubJubScalarMulFixedBaseGF2.WordRefinement
import Solution.BabyJubJubScalarMulFixedBaseGF2.SchoolMul

/-! Builder refinement for `mulSchool`, composed from the public rules `maskRule`,
`atRule`, `addWideRule`, `setWord`, `litBit`, `windowMulConstRule`, `reduceRule` and
`modAddRule`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Builder
open Binary

abbrev WordPairRep (t : Array K) (a : Word W × Word W) (b : Word Bool × Word Bool) :=
  WordRep t a.1 b.1 ∧ WordRep t a.2 b.2

theorem wordPairLater {o t : Array K} {a : Word W × Word W} {b : Word Bool × Word Bool}
    (h : WordPairRep o a b) (ht : Later o t) : WordPairRep t a b :=
  ⟨wordLater h.1 ht, wordLater h.2 ht⟩

/-- An `iterateM` loop refines its Boolean run for any state whose representation survives
later stages. -/
theorem iterateRule {σ τ : Type} {xs t : Array K} (Rep : Array K → σ → τ → Prop)
    (later : ∀ {old new : Array K} {x : σ} {y : τ}, Rep old x y → Later old new → Rep new x y)
    (f : Nat → σ → M σ) (g : Nat → τ → Id τ) {a : σ} {u : τ} (ha : Rep t a u)
    (h : ∀ ws, Later t ws → ∀ i acc bits, Rep ws acc bits →
      Runs xs ws (f i acc) (fun ws out => Rep ws out ((g i bits).run))) (n : Nat) :
    Runs xs t (iterateM f a n) (fun ws out => Rep ws out ((iterateM g u n).run)) := by
  induction n with
  | zero => exact Runs.pure fun _ he => later ha he
  | succ n ih =>
    unfold iterateM
    apply Runs.bind ih
    intro ws acc he hw
    exact h ws he n acc _ hw

theorem shiftInRule {t : Array K} {s : Word W} {c : W} {u : Word Bool} {z : Bool}
    (hs : WordRep t s u) (hc : Represents t c z) : WordRep t (shiftIn s c) (shiftIn u z) := by
  intro i
  unfold shiftIn
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact hs ⟨_, by assumption⟩
  · exact hc

attribute [local irreducible] Vector.ofFnM ripple addWide mask

theorem schoolStepRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) (i : Nat)
    {st : Word W × Word W} {sv : Word Bool × Word Bool} (hs : WordPairRep t st sv) :
    Runs xs t (schoolStep (gates xs.size) a b i st)
      (fun ws o => WordPairRep ws o ((schoolStep boolGates u v i sv).run)) := by
  unfold schoolStep
  apply Runs.bind (maskRule (atRule (xs := xs) hb i) ha)
  intro t₁ term h₁ hterm
  apply Runs.bind (addWideRule (wordLater hs.2 h₁) hterm)
  rintro t₂ ⟨sum, carry⟩ h₂ hr
  apply Runs.pure
  intro t₃ h₃
  exact ⟨setWord (wordLater hs.1 ((h₁.trans h₂).trans h₃)) i ((hr.1 ⟨0, by decide⟩).later h₃),
    shiftInRule (wordLater hr.1 h₃) (hr.2.later h₃)⟩

attribute [local irreducible] schoolStep iterateM

/-- The loop's steps and start state are passed explicitly: leaving them to unification
sends `whnf` into the 253-step loop. -/
theorem schoolProductRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (schoolProduct (gates xs.size) a b)
      (fun ws o => WordPairRep ws o ((schoolProduct boolGates u v).run)) := by
  unfold schoolProduct
  apply Runs.bind (maskRule (atRule (xs := xs) hb 0) ha)
  intro t₁ first h₁ hf
  have hstart : WordPairRep t₁ (first, shiftIn first ((gates xs.size).const false))
      ((mask boolGates (wireAt boolGates v 0) u).run,
        shiftIn (mask boolGates (wireAt boolGates v 0) u).run false) :=
    ⟨hf, shiftInRule hf (litBit xs t₁ false)⟩
  exact iterateRule WordPairRep wordPairLater (fun i => schoolStep (gates xs.size) a b (i+1))
    (fun i => schoolStep boolGates u v (i+1)) hstart
    (fun ws he i _ _ hr => schoolStepRule (wordLater ha (h₁.trans he))
      (wordLater hb (h₁.trans he)) (i+1) hr) 253

attribute [local irreducible] schoolProduct windowMulConst reduce modAdd

theorem mulSchoolRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (mulSchool (gates xs.size) a b)
      (fun ws o => WordRep ws o ((mulSchool boolGates u v).run)) := by
  unfold mulSchool
  apply Runs.bind (schoolProductRule ha hb)
  rintro t₁ ⟨low, high⟩ h₁ hp
  apply Runs.bind (windowMulConstRule _ hp.2)
  intro t₂ folded h₂ hf
  apply Runs.bind (reduceRule (wordLater hp.1 h₂) (litBit xs t₂ false))
  intro t₃ reduced h₃ hr
  exact modAddRule hr (wordLater hf h₃)

end Solution.BabyJubJubScalarMulFixedBaseGF2.Builder
