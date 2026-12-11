import Solution.PoseidonBN254BLS12381.WitnessLeaves

namespace Solution.PoseidonBN254BLS12381.Baseline.Access

open Challenge.Instances.PoseidonBN254BLS12381.Interface

private abbrev lanes {A : Type} (p : Nat → A → Prop) (n : Nat) (a : Vector A 3) :=
  ∀ i : Fin 3, p n a[i]

private theorem triple {A : Type} {p : A → Prop} {x y z : A} (hx : p x) (hy : p y) (hz : p z) :
    ∀ i : Fin 3, p (#v[x,y,z][i]) := by
  intro i
  obtain ⟨i,hi⟩ := i
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

private theorem fifth {n : Nat} {x : Wire} (hx : Reads n x) :
    Safe n (Schedule.fifth arithmetic x) Reads := by
  apply Safe.bind (unpackSafe hx)
  intro n₁ h₁ a ha
  apply Safe.bind (mulSafe ha ha)
  intro n₂ h₂ x₂ hx₂
  apply Safe.bind (unpackSafe hx₂)
  intro n₃ h₃ b hb
  apply Safe.bind (mulSafe hb hb)
  intro n₄ h₄ x₄ hx₄
  apply Safe.bind (unpackSafe hx₄)
  intro n₅ h₅ c hc
  exact mulSafe hc (wordLater ha (by omega))

private theorem mixColumn {n : Nat} {s : Vector Word 3} (hs : lanes WordReads n s) (j : Fin 3) :
    Safe n (Schedule.mixColumn arithmetic s j) Reads := by
  apply Safe.bind (mulSafe (hs 0) (constLimbsRead _ _))
  intro n₁ h₁ a ha
  apply Safe.bind (mulSafe (wordLater (hs 1) h₁) (constLimbsRead _ _))
  intro n₂ h₂ b hb
  apply Safe.bind (mulSafe (wordLater (hs 2) (by omega)) (constLimbsRead _ _))
  intro n₃ h₃ c hc
  apply Safe.bind (addSafe (readsLater ha (by omega)) (readsLater hb h₃))
  intro n₄ h₄ ab hab
  exact addSafe hab (readsLater hc h₄)

private theorem mix {n : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) :
    Safe n (Schedule.mix arithmetic s) (lanes Reads) := by
  apply Safe.bind (unpackSafe (hs 0))
  intro n₁ h₁ a ha
  apply Safe.bind (unpackSafe (readsLater (hs 1) h₁))
  intro n₂ h₂ b hb
  apply Safe.bind (unpackSafe (readsLater (hs 2) (by omega)))
  intro n₃ h₃ c hc
  have hw {k} (hk : n₃ ≤ k) : lanes WordReads k #v[a,b,c] :=
    triple (wordLater ha (by omega)) (wordLater hb (by omega)) (wordLater hc hk)
  apply Safe.bind (mixColumn (hw le_rfl) 0)
  intro n₄ h₄ x hx
  apply Safe.bind (mixColumn (hw h₄) 1)
  intro n₅ h₅ y hy
  apply Safe.bind (mixColumn (hw (Nat.le_trans h₄ h₅)) 2)
  intro n₆ h₆ z hz
  exact Safe.pure _ (fun k hk => triple (readsLater hx (by omega)) (readsLater hy (by omega)) (readsLater hz hk))

private theorem ark {n : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) (off : Nat) :
    Safe n (Schedule.ark arithmetic off s) (lanes Reads) := by
  apply Safe.bind (addSafe (hs 0) (constReads _ _))
  intro n₁ h₁ x hx
  apply Safe.bind (addSafe (readsLater (hs 1) h₁) (constReads _ _))
  intro n₂ h₂ y hy
  apply Safe.bind (addSafe (readsLater (hs 2) (by omega)) (constReads _ _))
  intro n₃ h₃ z hz
  exact Safe.pure _ (fun k hk => triple (readsLater hx (by omega)) (readsLater hy (by omega)) (readsLater hz hk))

private theorem fullSbox {n : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) :
    Safe n (Schedule.fullSbox arithmetic s) (lanes Reads) := by
  apply Safe.bind (fifth (hs 0))
  intro n₁ h₁ x hx
  apply Safe.bind (fifth (readsLater (hs 1) h₁))
  intro n₂ h₂ y hy
  apply Safe.bind (fifth (readsLater (hs 2) (by omega)))
  intro n₃ h₃ z hz
  exact Safe.pure _ (fun k hk => triple (readsLater hx (by omega)) (readsLater hy (by omega)) (readsLater hz hk))

private theorem full {n : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) (off : Nat) :
    Safe n (Schedule.fullRound arithmetic off s) (lanes Reads) :=
  Safe.bind (fullSbox hs) fun _ _ _ hb => Safe.bind (ark hb off) fun _ _ _ ha => mix ha

private theorem partialStep {n : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) (off : Nat) :
    Safe n (Schedule.partialRound arithmetic off s) (lanes Reads) := by
  apply Safe.bind (fifth (hs 0))
  intro n₁ h₁ x hx
  apply Safe.bind (addSafe hx (constReads _ _))
  intro n₂ h₂ y hy
  exact mix (triple hy (readsLater (hs 1) (by omega)) (readsLater (hs 2) (by omega)))

private theorem fold {α : Type} {p : Nat → α → Prop}
    (f : α → Nat → Circuit Host α) (step : ∀ {k v}, p k v → ∀ i, Safe k (f v i) p)
    (later : ∀ {k k' v}, p k v → k ≤ k' → p k' v)
    (is : List Nat) {s : α} {n : Nat} (hs : p n s) : Safe n (is.foldlM f s) p := by
  induction is generalizing n s with
  | nil => exact Safe.pure _ fun _ he => later hs he
  | cons i _ ih => exact Safe.bind (step hs i) fun _ _ _ ha => ih ha

private theorem stateLater {n k : Nat} {s : Vector Wire 3} (hs : lanes Reads n s) (hk : n ≤ k) :
    lanes Reads k s := fun i => readsLater (hs i) hk

attribute [local irreducible] Schedule.fullRound Schedule.partialRound

theorem runSafe {n : Nat} {x y : Wire} (hx : Reads n x) (hy : Reads n y) :
    Safe n (Schedule.run arithmetic x y) Reads := by
  unfold Schedule.run
  apply Safe.bind (ark (triple (constReads _ 0) hx hy) 0)
  intro n₁ _ s hs
  apply Safe.bind (fold (p := lanes Reads) _ (fun hv i => full hv (3+3*i)) stateLater _ hs)
  intro n₂ _ s hs
  apply Safe.bind (fold (p := lanes Reads) _ (fun hv i => partialStep hv (15+i)) stateLater _ hs)
  intro n₃ _ s hs
  apply Safe.bind (fold (p := lanes Reads) _ (fun hv i => full hv (72+3*i)) stateLater _ hs)
  intro n₄ _ s hs
  apply Safe.bind (fullSbox hs)
  intro n₅ _ s hs
  apply Safe.bind (unpackSafe (hs 0))
  intro n₆ h₆ a ha
  apply Safe.bind (unpackSafe (readsLater (hs 1) h₆))
  intro n₇ h₇ b hb
  apply Safe.bind (unpackSafe (readsLater (hs 2) (by omega)))
  intro n₈ h₈ c hc
  exact mixColumn (triple (wordLater ha (by omega)) (wordLater hb h₈) hc) 0

theorem computableWitness (n : Nat) (input : Var Input Host)
    (hi : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Host => eval env input)) :
    Circuit.ComputableWitnesses (Baseline.main input) n := by
  have hx : Reads n input.1 := fun env env' he => by
    simpa only [circuit_norm] using congrArg Prod.fst (hi env env' he)
  have hy : Reads n input.2 := fun env env' he => by
    simpa only [circuit_norm] using congrArg Prod.snd (hi env env' he)
  exact (runSafe hx hy n le_rfl).1

end Solution.PoseidonBN254BLS12381.Baseline.Access
