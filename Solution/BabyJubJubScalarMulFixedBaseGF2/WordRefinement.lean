import Solution.BabyJubJubScalarMulFixedBaseGF2.BuilderSemantics

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Builder
open Binary

attribute [local irreducible] Runs

abbrev WordRep (t : Array K) (a : Word W) (b : Word Bool) := ∀ i : Fin 254, Represents t a[i] b[i]
abbrev PairPost (b : Bool × Bool) (t : Array K) (a : W × W) :=
  Represents t a.1 b.1 ∧ Represents t a.2 b.2
abbrev WidePost (b : Word Bool × Bool) (t : Array K) (a : Word W × W) :=
  WordRep t a.1 b.1 ∧ Represents t a.2 b.2

theorem wordLater {o t : Array K} {a : Word W} {b : Word Bool} (h : WordRep o a b)
    (ht : Later o t) : WordRep t a b := fun i => (h i).later ht

theorem litBit (xs t : Array K) (b : Bool) : Represents t ((gates xs.size).const b) b :=
  fun _ => rfl

theorem literalRule (xs t : Array K) (k : Nat) :
    WordRep t (literal (gates xs.size) k) (literal boolGates k) := by
  intro i
  simpa [literal, boolGates] using litBit xs t (k.testBit i)

theorem atRule {xs t : Array K} {a : Word W} {b : Word Bool} (h : WordRep t a b) (i : Nat) :
    Represents t (wireAt (gates xs.size) a i) (wireAt boolGates b i) := by
  by_cases hi : i < 254
  · simpa [wireAt, hi] using h ⟨i, hi⟩
  · simpa [wireAt, hi, boolGates] using litBit xs t false

theorem fullAdderRule {xs t : Array K} {a b c : W} {u v z : Bool}
    (ha : Represents t a u) (hb : Represents t b v) (hc : Represents t c z) :
    Runs xs t (fullAdder (gates xs.size) a b c) (PairPost ((fullAdder boolGates u v z).run)) := by
  unfold fullAdder
  apply Runs.bind (runXor ha hb)
  intro t₁ d h₁ hd
  apply Runs.bind (runXor hd (hc.later h₁))
  intro t₂ sum h₂ hsum
  have h₀₂ := h₁.trans h₂
  apply Runs.bind (runXor (ha.later h₀₂) (hc.later h₀₂))
  intro t₃ e h₃ he
  apply Runs.bind (runAnd (hd.later (h₂.trans h₃)) he)
  intro t₄ f h₄ hf
  apply Runs.bind (runXor (ha.later ((h₀₂.trans h₃).trans h₄)) hf)
  intro t₅ carry h₅ hcarry
  apply Runs.pure
  intro t₆ h₆
  exact ⟨hsum.later (((h₃.trans h₄).trans h₅).trans h₆), hcarry.later h₆⟩

theorem constAdderRule {xs t : Array K} (k : Bool) {a c : W} {u z : Bool}
    (ha : Represents t a u) (hc : Represents t c z) :
    Runs xs t (constAdder (gates xs.size) k a c) (PairPost ((constAdder boolGates k u z).run)) := by
  unfold constAdder
  apply Runs.bind (runXor ha hc)
  intro t₁ s h₁ hs
  apply Runs.bind (runAnd (ha.later h₁) (hc.later h₁))
  intro t₂ ab h₂ hab
  cases k
  · exact Runs.pure fun _ he => ⟨hs.later (h₂.trans he), hab.later he⟩
  · apply Runs.bind (runXor (hs.later h₂) (litBit xs t₂ true))
    intro t₃ bit h₃ hbit
    apply Runs.bind (runXor (hs.later (h₂.trans h₃)) (hab.later h₃))
    intro t₄ carry h₄ hcarry
    exact Runs.pure fun _ he => ⟨hbit.later (h₄.trans he), hcarry.later he⟩

theorem setWord {t : Array K} {a : Word W} {b : Word Bool} (h : WordRep t a b)
    (i : Nat) {w : W} {v : Bool} (hw : Represents t w v) :
    WordRep t (a.setIfInBounds i w) (b.setIfInBounds i v) := by
  intro j
  by_cases he : i = j.val
  · subst i; simpa using hw
  · simpa [Vector.getElem_setIfInBounds, he] using h j

theorem rippleRule {xs t : Array K} (f : Nat → W → M (W × W))
    (g : Nat → Bool → Id (Bool × Bool)) (a : Word W × W) (b : Word Bool × Bool)
    (h : WidePost b t a)
    (step : ∀ ws, Later t ws → ∀ i w v, Represents ws w v →
      Runs xs ws (f i w) (PairPost ((g i v).run))) (n : Nat) :
    Runs xs t (ripple f a n) (WidePost ((ripple g b n).run)) := by
  induction n with
  | zero => exact Runs.pure fun _ he => ⟨wordLater h.1 he, h.2.later he⟩
  | succ n ih =>
    unfold ripple
    apply Runs.bind ih
    intro t₁ out h₁ hr
    rcases out with ⟨out, carry⟩
    apply Runs.bind (step _ h₁ n _ _ hr.2)
    intro t₂ p h₂ hp
    rcases p with ⟨s,c⟩
    apply Runs.pure
    intro t₃ h₃
    exact ⟨setWord (wordLater hr.1 (h₂.trans h₃)) n (hp.1.later h₃), hp.2.later h₃⟩

theorem addWideRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (addWide (gates xs.size) a b) (WidePost ((addWide boolGates u v).run)) :=
  rippleRule _ _ _ _ ⟨ha, litBit xs t false⟩ (fun _ he i _ _ hc =>
    fullAdderRule (atRule (wordLater ha he) i) (atRule (wordLater hb he) i) hc) _

/-- Lift elementwise gates across a word without expanding its 254 bits. -/
theorem vectorRule {n : Nat} {xs t : Array K} (f : Fin n → M W) (b : Fin n → Bool)
    (h : ∀ i ws, Later t ws → Runs xs ws (f i) (BitPost (b i))) :
    Runs xs t (Vector.ofFnM f) (fun ws a => ∀ i : Fin n, Represents ws a[i] (b i)) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact Runs.pure fun _ _ i => Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    apply Runs.bind (ih (fun i => f i.castSucc) (fun i => b i.castSucc)
      (fun i => h i.castSucc))
    intro t₁ a h₁ ha
    apply Runs.bind (h (Fin.last n) _ h₁)
    intro t₂ w h₂ hw
    apply Runs.pure
    intro t₃ h₃ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hw.later h₃
    · simpa using (ha j).later (h₂.trans h₃)

attribute [local irreducible] Vector.ofFnM ripple addWide

private theorem vectorId {n : Nat} (a : Fin n → Bool) :
    (Vector.ofFnM (m := Id) a).run = Vector.ofFn a := Vector.ofFnM_pure (m := Id) (f := a)

theorem maskRule {xs t : Array K} {w : W} {v : Bool} {a : Word W} {b : Word Bool}
    (hw : Represents t w v) (ha : WordRep t a b) :
    Runs xs t (mask (gates xs.size) w a) (fun ws r => WordRep ws r ((mask boolGates v b).run)) := by
  unfold mask
  rw [vectorId]
  simp only [WordRep, Fin.getElem_fin, Vector.getElem_ofFn]
  exact vectorRule _ _ (fun i _ he => runAnd (hw.later he) ((ha i).later he))

theorem reduceRule {xs t : Array K} {w : W} {v : Bool} {a : Word W} {b : Word Bool}
    (ha : WordRep t a b) (hw : Represents t w v) :
    Runs xs t (reduce (gates xs.size) a w) (fun ws r => WordRep ws r ((reduce boolGates b v).run)) := by
  unfold reduce
  apply Runs.bind (rippleRule _ _ (a, (gates xs.size).const false) (b, false) ⟨ha, litBit xs t false⟩
    (fun _ he i _ _ hc => constAdderRule ((2^254-modulus).testBit i)
      (atRule (wordLater ha he) i) hc) 254)
  intro t₁ acc h₁ hr
  obtain ⟨out, carry⟩ := acc
  apply Runs.bind (runXor (hw.later h₁) hr.2)
  intro t₂ sel h₂ hsel
  let bv := (ripple (fun i c => constAdder boolGates ((2^254-modulus).testBit i)
    (wireAt boolGates b i) c) (b,false) 254).run
  change Runs _ _ _ (fun ws r => WordRep ws r
    ((Vector.ofFnM (m := Id) (fun i => mux boolGates (v ^^ bv.2) b[i] bv.1[i])).run))
  rw [vectorId]
  simp only [WordRep, Fin.getElem_fin, Vector.getElem_ofFn]
  exact vectorRule _ _ (fun i _ he => runMux (hsel.later he)
    ((ha i).later ((h₁.trans h₂).trans he)) ((hr.1 i).later (h₂.trans he)))

attribute [local irreducible] reduce

theorem modAddRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (modAdd (gates xs.size) a b) (fun ws o => WordRep ws o ((modAdd boolGates u v).run)) := by
  unfold modAdd
  apply Runs.bind (addWideRule ha hb)
  rintro t₁ ⟨sum,carry⟩ he hr
  exact reduceRule hr.1 hr.2

theorem subStepRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) (i : Nat) {c : W} {z : Bool}
    (hc : Represents t c z) :
    Runs xs t (subStep (gates xs.size) a b i c) (PairPost ((subStep boolGates u v i z).run)) := by
  unfold subStep
  apply Runs.bind (runXor (atRule (xs := xs) hb i) (litBit xs t true))
  intro t₁ nb h₁ hnb
  exact fullAdderRule (atRule (wordLater ha h₁) i) hnb (hc.later h₁)

theorem maskedModulusRule {xs t : Array K} {w : W} {b : Bool} (h : Represents t w b) :
    WordRep t (maskedModulus (gates xs.size) w) (maskedModulus boolGates b) := by
  intro i
  simp only [maskedModulus, Fin.getElem_fin, Vector.getElem_ofFn]
  by_cases hc : modulus.testBit i
  · simpa [hc] using h
  · simpa [hc] using litBit xs t false

theorem modSubRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (modSub (gates xs.size) a b) (fun ws o => WordRep ws o ((modSub boolGates u v).run)) := by
  unfold modSub
  apply Runs.bind (rippleRule _ _ (a, (gates xs.size).const true) (u, true) ⟨ha, litBit xs t true⟩
    (fun _ he i _ _ hc => subStepRule (wordLater ha he) (wordLater hb he) i hc) 254)
  rintro t₁ ⟨diff, carry⟩ h₁ hr
  apply Runs.bind (runXor hr.2 (litBit xs t₁ true))
  intro t₂ borrow h₂ hborrow
  apply Runs.bind (addWideRule (wordLater hr.1 h₂) (maskedModulusRule (xs := xs) hborrow))
  rintro t₃ ⟨out, c⟩ h₃ hout
  exact Runs.pure fun _ he => wordLater hout.1 he

theorem selectRule {xs t : Array K} {s : W} {c : Bool} {a b : Word W} {u v : Word Bool}
    (hs : Represents t s c) (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (select (gates xs.size) s a b)
      (fun ws r => WordRep ws r ((select boolGates c u v).run)) := by
  unfold select
  rw [vectorId]
  simp only [WordRep, Fin.getElem_fin, Vector.getElem_ofFn]
  exact vectorRule _ _ (fun i _ he => runMux (hs.later he) ((hb i).later he) ((ha i).later he))

theorem doubleRule {xs t : Array K} {a : Word W} {u : Word Bool} (ha : WordRep t a u) :
    Runs xs t (double (gates xs.size) a) (fun ws o => WordRep ws o ((double boolGates u).run)) := by
  unfold double
  apply reduceRule _ (ha 253)
  intro i
  unfold shift
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact litBit xs t false
  · exact ha ⟨_, by omega⟩

private theorem xorWordRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (Vector.ofFnM fun i => (gates xs.size).xor a[i] b[i])
      (fun ws r => WordRep ws r ((Vector.ofFnM (m := Id) fun i => boolGates.xor u[i] v[i]).run)) := by
  rw [vectorId]
  simp only [WordRep, Fin.getElem_fin, Vector.getElem_ofFn]
  exact vectorRule _ _ (fun i _ he => runXor ((ha i).later he) ((hb i).later he))

private theorem windowTreeRule {xs t : Array K} (table : Nat → Nat) {a : Word W} {u : Word Bool}
    (ha : WordRep t a u) (offset depth base : Nat) {enable : W} {b : Bool} (hb : Represents t enable b) :
    Runs xs t (windowTree (gates xs.size) table a offset depth base enable)
      (fun ws r => WordRep ws r ((windowTree boolGates table u offset depth base b).run)) := by
  induction depth generalizing t base enable b with
  | zero =>
    apply Runs.pure
    intro ws he i
    simp only [windowTree, Id.run, pure, Fin.getElem_fin, Vector.getElem_ofFn]
    split
    · exact hb.later he
    · exact litBit xs ws false
  | succ d ih =>
    rw [windowTree, windowTree]
    apply Runs.bind (runAnd hb (atRule (xs := xs) ha (offset + d)))
    intro s₁ high e₁ highRep
    apply Runs.bind (runXor (hb.later e₁) highRep)
    intro s₂ low e₂ lowRep
    have ee := e₁.trans e₂
    apply Runs.bind (ih (wordLater ha ee) base lowRep)
    intro s₃ left e₃ leftRep
    apply Runs.bind (ih (wordLater ha (ee.trans e₃)) (base + 2 ^ d) (highRep.later (e₂.trans e₃)))
    intro s₄ right e₄ rightRep
    exact xorWordRule (wordLater leftRep e₄) rightRep

private theorem windowTermRule {xs t : Array K} (k : Nat) {a : Word W} {u : Word Bool}
    (ha : WordRep t a u) (i : Nat) :
    Runs xs t (windowTerm (gates xs.size) k a i)
      (fun ws r => WordRep ws r ((windowTerm boolGates k u i).run)) :=
  windowTreeRule _ ha _ 8 0 (litBit xs t true)

theorem windowSumRule {xs t : Array K} (k : Nat) {a : Word W} {u : Word Bool}
    (ha : WordRep t a u) (n : Nat) :
    Runs xs t (windowSum (gates xs.size) k a n)
      (fun ws r => WordRep ws r ((windowSum boolGates k u n).run)) := by
  induction n with
  | zero => exact windowTermRule k ha 0
  | succ n ih =>
    unfold windowSum
    apply Runs.bind ih
    intro s₁ sum e₁ sumRep
    apply Runs.bind (windowTermRule k (wordLater ha e₁) (n + 1))
    intro s₂ term e₂ termRep
    exact modAddRule (wordLater sumRep e₂) termRep

theorem windowMulConstRule {xs t : Array K} (k : Nat) {a : Word W} {u : Word Bool}
    (ha : WordRep t a u) :
    Runs xs t (windowMulConst (gates xs.size) k a)
      (fun ws r => WordRep ws r ((windowMulConst boolGates k u).run)) := by
  unfold windowMulConst
  exact windowSumRule k ha 31

end Solution.BabyJubJubScalarMulFixedBaseGF2.Builder
