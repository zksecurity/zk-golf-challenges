import Solution.PoseidonBN254GF2.WordRefinement

namespace Solution.PoseidonBN254GF2.Builder
open Binary
set_option Elab.async false
private abbrev Ops (xs : Array K) := wordOps (gates xs.size)
private abbrev BoolOps := wordOps boolGates
abbrev LanesRep (t : Array K) (a : Vector (Word W) 3) (u : Vector (Word Bool) 3) :=
  ∀ i : Fin 3, WordRep t a[i] u[i]

attribute [local irreducible] Runs Binary.modAdd Binary.modMul Binary.windowMulConst
  Binary.addWide Binary.ripple Binary.horner Binary.reduce Vector.ofFnM Binary.fullRound Binary.partialRound
  Binary.rounds Binary.pow5 Binary.map3 Binary.mixLane Binary.ark
set_option maxRecDepth 2048

private theorem map3Rule {xs t : Array K} (f : Fin 3 → M (Word W)) (g : Fin 3 → Id (Word Bool))
    (h : ∀ i ws, Later t ws → Runs xs ws (f i) (fun ws w => WordRep ws w ((g i).run))) :
    Runs xs t (map3 f) (fun ws r => LanesRep ws r ((map3 g).run)) := by
  unfold map3
  apply Runs.bind (h 0 _ (Later.refl _))
  intro t₁ a h₁ ha
  apply Runs.bind (h 1 _ h₁)
  intro t₂ b h₂ hb
  apply Runs.bind (h 2 _ (h₁.trans h₂))
  intro t₃ c h₃ hc
  apply Runs.pure
  intro t₄ h₄ i
  fin_cases i
  · exact wordLater ha ((h₂.trans h₃).trans h₄)
  · exact wordLater hb (h₃.trans h₄)
  · exact wordLater hc h₄

section Generic
variable (left : ScalarOps M (Word W)) (right : ScalarOps Id (Word Bool))
structure Simulates (xs : Array K) : Prop where
  literal (t : Array K) (k : Nat) : WordRep t (left.literal k) (right.literal k)
  add {t a b u v} : WordRep t a u → WordRep t b v →
    Runs xs t (left.add a b) (fun ws w => WordRep ws w ((right.add u v).run))
  mul {t a b u v} : WordRep t a u → WordRep t b v →
    Runs xs t (left.mul a b) (fun ws w => WordRep ws w ((right.mul u v).run))
  mulConst (k : Nat) {t a u} : WordRep t a u →
    Runs xs t (left.mulConst k a) (fun ws w => WordRep ws w ((right.mulConst k u).run))
variable {left right} {xs : Array K} (laws : Simulates left right xs)
include laws

private theorem pow5Rule {t : Array K} {a : Word W} {u : Word Bool} (h : WordRep t a u) :
    Runs xs t (pow5 left a) (fun ws w => WordRep ws w ((pow5 right u).run)) := by
  unfold pow5
  apply Runs.bind (laws.mul h h)
  intro t₁ s h₁ hs
  apply Runs.bind (laws.mul hs hs)
  intro t₂ f h₂ hf
  exact laws.mul hf (wordLater h (h₁.trans h₂))

private theorem mixRule {t : Array K} {a : Vector (Word W) 3} {u : Vector (Word Bool) 3}
    (h : LanesRep t a u) (j : Fin 3) :
    Runs xs t (mixLane left j a) (fun ws w => WordRep ws w ((mixLane right j u).run)) := by
  unfold mixLane
  apply Runs.bind (laws.mulConst _ (h 0))
  intro t₁ x h₁ hx
  apply Runs.bind (laws.mulConst _ (wordLater (h 1) h₁))
  intro t₂ y h₂ hy
  apply Runs.bind (laws.mulConst _ (wordLater (h 2) (h₁.trans h₂)))
  intro t₃ z h₃ hz
  apply Runs.bind (laws.add (wordLater hx (h₂.trans h₃)) (wordLater hy h₃))
  intro t₄ d h₄ hd
  exact laws.add hd (wordLater hz h₄)

private theorem arkRule {t : Array K} {a : Vector (Word W) 3} {u : Vector (Word Bool) 3}
    (h : LanesRep t a u) (off : Nat) :
    Runs xs t (ark left off a) (fun ws w => LanesRep ws w ((ark right off u).run)) := by
  unfold ark
  apply map3Rule
  intro i ws he
  exact laws.add (wordLater (h i) he) (laws.literal ws _)

private theorem fullRule {t : Array K} {a : Vector (Word W) 3} {u : Vector (Word Bool) 3}
    (h : LanesRep t a u) (off : Nat) :
    Runs xs t (fullRound left off a) (fun ws w => LanesRep ws w ((fullRound right off u).run)) := by
  unfold fullRound
  apply Runs.bind (map3Rule _ _ (fun i ws he => pow5Rule laws (wordLater (h i) he)))
  intro t₁ boxed h₁ hbox
  apply Runs.bind (arkRule laws hbox off)
  intro t₂ shifted h₂ hshift
  exact map3Rule _ _ fun i _ he => mixRule laws (fun j => wordLater (hshift j) he) i

private theorem partialRule {t : Array K} {a : Vector (Word W) 3} {u : Vector (Word Bool) 3}
    (h : LanesRep t a u) (off : Nat) :
    Runs xs t (partialRound left off a) (fun ws w => LanesRep ws w ((partialRound right off u).run)) := by
  unfold partialRound
  apply Runs.bind (pow5Rule laws (h 0))
  intro t₁ boxed h₁ hbox
  apply Runs.bind (laws.add hbox (laws.literal t₁ _))
  intro t₂ shifted h₂ hshift
  apply map3Rule
  intro i ws he
  apply mixRule laws _ i
  intro j
  fin_cases j
  · simpa [Vector.getElem_set, Fin.getElem_fin, Id.run] using wordLater hshift he
  · simpa [Vector.getElem_set, Fin.getElem_fin, Id.run] using wordLater (h 1) ((h₁.trans h₂).trans he)
  · simpa [Vector.getElem_set, Fin.getElem_fin, Id.run] using wordLater (h 2) ((h₁.trans h₂).trans he)

omit laws in
private theorem roundsRule {xs t : Array K} {a : Vector (Word W) 3} {u : Vector (Word Bool) 3}
    (f : Nat → Vector (Word W) 3 → M (Vector (Word W) 3))
    (g : Nat → Vector (Word Bool) 3 → Id (Vector (Word Bool) 3))
    (step : ∀ ws a u, LanesRep ws a u → ∀ off, Runs xs ws (f off a) (fun ws w => LanesRep ws w ((g off u).run)))
    (h : LanesRep t a u) (stride n off : Nat) :
    Runs xs t (rounds f stride n off a) (fun ws w => LanesRep ws w ((rounds g stride n off u).run)) := by
  induction n generalizing t off a u with
  | zero => simp only [rounds]; exact Runs.pure fun _ he i => wordLater (h i) he
  | succ n ih =>
    unfold rounds
    apply Runs.bind (step _ _ _ h off)
    intro t' next he hn
    exact ih hn _


private theorem hashWithRule {t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (hashWith left a b) (fun ws o => WordRep ws o ((hashWith right u v).run)) := by
  unfold hashWith
  have hi : LanesRep t #v[left.literal 0,a,b] #v[right.literal 0,u,v] := by
    intro i
    fin_cases i
    · exact laws.literal t _
    · exact ha
    · exact hb
  apply Runs.bind (arkRule laws hi 0)
  intro _ s _ hs
  apply Runs.bind (roundsRule _ _ (fun _ _ _ h off => fullRule laws h off) hs 3 4 3)
  intro _ s _ hs
  apply Runs.bind (roundsRule _ _ (fun _ _ _ h off => partialRule laws h off) hs 1 57 15)
  intro _ s _ hs
  apply Runs.bind (roundsRule _ _ (fun _ _ _ h off => fullRule laws h off) hs 3 3 72)
  intro _ s _ hs
  apply Runs.bind (map3Rule _ _ (fun i _ he => pow5Rule laws (wordLater (hs i) he)))
  intro _ s _ hs
  exact mixRule laws hs 0

end Generic

theorem hashRule {xs t : Array K} {a b : Word W} {u v : Word Bool}
    (ha : WordRep t a u) (hb : WordRep t b v) :
    Runs xs t (Binary.hash (gates xs.size) a b) (fun ws o => WordRep ws o ((Binary.hash boolGates u v).run)) :=
  hashWithRule (left := Ops xs) (right := BoolOps) {
    literal := fun t k => literalRule xs t (k % ZkGolfPoseidon.modulus)
    add := modAddRule
    mul := modMulRule
    mulConst := fun k {_ _ _} h => windowMulConstRule k h } ha hb

end Solution.PoseidonBN254GF2.Builder
