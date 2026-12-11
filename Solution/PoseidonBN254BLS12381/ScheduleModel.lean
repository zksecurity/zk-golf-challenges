import Solution.PoseidonBN254BLS12381.ScheduleProof

namespace Solution.PoseidonBN254BLS12381.Baseline.Schedule

open Specs.Poseidon (M_t3 C_t3)
private abbrev Fr := Specs.Poseidon.F
variable {m : Type → Type} [Monad m] {W L : Type} {g : Arithmetic m W L}

/-- A postcondition interpreter for the two representations used by the schedule. -/
structure Model (g : Arithmetic m W L) where
  judge : {α : Type} → m α → (α → Prop) → Prop
  pureRule : ∀ {α : Type} {a : α} {p : α → Prop}, p a → judge (pure a) p
  bindRule : ∀ {α β : Type} {f : m α} {k : α → m β} {p : α → Prop} {q : β → Prop},
    judge f p → (∀ a, p a → judge (k a) q) → judge (f >>= k) q
  weaken : ∀ {α : Type} {f : m α} {p q : α → Prop},
    judge f p → (∀ a, p a → q a) → judge f q
  wire : W → Fr → Prop
  limbs : L → Fr → Prop
  constRule : ∀ k, wire (g.const k) k
  constLimbsRule : ∀ k, limbs (g.constLimbs k) k
  unpackRule : ∀ {x a}, wire x a → judge (g.unpack x) (fun t => limbs t a)
  addRule : ∀ {x y a b}, wire x a → wire y b → judge (g.add x y) (fun z => wire z (a+b))
  mulRule : ∀ {x y a b}, limbs x a → limbs y b → judge (g.mulWords x y) (fun z => wire z (a*b))

namespace Model
variable (h : Model g)

private abbrev state (w : Vector W 3) (u : Vector Fr 3) := ∀ i : Fin 3, h.wire w[i] u[i]
private abbrev words (z : Vector L 3) (u : Vector Fr 3) := ∀ i : Fin 3, h.limbs z[i] u[i]

private theorem triple {α β : Type} (rel : α → β → Prop) {a b c : α} {x y z : β}
    (ha : rel a x) (hb : rel b y) (hc : rel c z) :
    ∀ i : Fin 3, rel (#v[a,b,c][i]) (#v[x,y,z][i]) := by
  rintro ⟨i, hi⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem fifthRule {x : W} {u : Fr} (hx : h.wire x u) :
    h.judge (fifth g x) (fun z => h.wire z (fifth fieldArithmetic u).run) := by
  unfold fifth
  apply h.bindRule (h.unpackRule hx)
  intro a ha
  apply h.bindRule (h.mulRule ha ha)
  intro xx hxx
  apply h.bindRule (h.unpackRule hxx)
  intro b hb
  apply h.bindRule (h.mulRule hb hb)
  intro xxxx hxxxx
  apply h.bindRule (h.unpackRule hxxxx)
  intro c hc
  exact h.mulRule hc ha

private theorem columnRule (i : Fin 3) {zs : Vector L 3} {u : Vector Fr 3} (hz : h.words zs u) :
    h.judge (mixColumn g zs i) (fun y => h.wire y (mixColumn fieldArithmetic u i).run) := by
  unfold mixColumn
  apply h.bindRule (h.mulRule (hz 0) (h.constLimbsRule _))
  intro a ha
  apply h.bindRule (h.mulRule (hz 1) (h.constLimbsRule _))
  intro b hb
  apply h.bindRule (h.mulRule (hz 2) (h.constLimbsRule _))
  intro c hc
  apply h.bindRule (h.addRule ha hb)
  intro ab hab
  exact h.addRule hab hc

attribute [local irreducible] mixColumn fifth

private theorem mixRule {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u) :
    h.judge (mix g xs) (fun ys => h.state ys (mix fieldArithmetic u).run) := by
  unfold mix
  apply h.bindRule (h.unpackRule (hs 0))
  intro a ha
  apply h.bindRule (h.unpackRule (hs 1))
  intro b hb
  apply h.bindRule (h.unpackRule (hs 2))
  intro c hc
  have hz : h.words #v[a,b,c] #v[u[0],u[1],u[2]] := triple _ ha hb hc
  apply h.bindRule (h.columnRule 0 hz)
  intro x hx
  apply h.bindRule (h.columnRule 1 hz)
  intro y hy
  apply h.bindRule (h.columnRule 2 hz)
  intro z hz
  exact h.pureRule (triple _ hx hy hz)

private theorem arkRule (off : Nat) {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u) :
    h.judge (ark g off xs) (fun ys => h.state ys (ark fieldArithmetic off u).run) := by
  unfold ark
  apply h.bindRule (h.addRule (hs 0) (h.constRule _))
  intro x hx
  apply h.bindRule (h.addRule (hs 1) (h.constRule _))
  intro y hy
  apply h.bindRule (h.addRule (hs 2) (h.constRule _))
  intro z hz
  exact h.pureRule (triple _ hx hy hz)

private theorem sboxRule {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u) :
    h.judge (fullSbox g xs) (fun ys => h.state ys (fullSbox fieldArithmetic u).run) := by
  unfold fullSbox
  apply h.bindRule (h.fifthRule (hs 0))
  intro x hx
  apply h.bindRule (h.fifthRule (hs 1))
  intro y hy
  apply h.bindRule (h.fifthRule (hs 2))
  intro z hz
  exact h.pureRule (triple _ hx hy hz)

attribute [local irreducible] mix ark fullSbox

private theorem fullRule (off : Nat) {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u) :
    h.judge (fullRound g off xs) (fun ys => h.state ys (fullRound fieldArithmetic off u).run) := by
  unfold fullRound
  apply h.bindRule (h.sboxRule hs)
  intro boxed hb
  apply h.bindRule (h.arkRule off hb)
  intro added ha
  exact h.mixRule ha

private theorem partialRule (off : Nat) {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u) :
    h.judge (partialRound g off xs) (fun ys => h.state ys (partialRound fieldArithmetic off u).run) := by
  unfold partialRound
  apply h.bindRule (h.fifthRule (hs 0))
  intro boxed hb
  apply h.bindRule (h.addRule hb (h.constRule _))
  intro shifted ha
  exact h.mixRule (triple _ ha (hs 1) (hs 2))

private theorem foldRule {xs : Vector W 3} {u : Vector Fr 3} (hs : h.state xs u)
    (f : Vector W 3 → Nat → m (Vector W 3)) (f' : Vector Fr 3 → Nat → Id (Vector Fr 3))
    (step : ∀ i x y, h.state x y → h.judge (f x i) (fun z => h.state z (f' y i).run))
    (indices : List Nat) :
    h.judge (indices.foldlM f xs) (fun z => h.state z (indices.foldlM f' u).run) := by
  induction indices generalizing xs u with
  | nil => exact h.pureRule hs
  | cons i is ih =>
    rw [List.foldlM_cons]
    exact h.bindRule (step _ _ _ hs) (fun x hx => ih hx)

attribute [local irreducible] fullRound partialRound

/-- Any implementation of the five scalar operations that respects the packed
and limb representations computes the shared challenge digest. -/
theorem runRule {x y : W} {u v : Fr} (hx : h.wire x u) (hy : h.wire y v) :
    h.judge (run g x y) (fun z => h.wire z (Specs.Poseidon.poseidon2 #v[u,v])) := by
  rw [← run_field_eq]
  unfold run
  apply h.bindRule (h.arkRule 0 (triple _ (h.constRule 0) hx hy))
  intro s hs
  apply h.bindRule (h.foldRule hs _ _ (fun i _ _ => h.fullRule (3+3*i)) _)
  intro s hs
  apply h.bindRule (h.foldRule hs _ _ (fun i _ _ => h.partialRule (15+i)) _)
  intro s hs
  apply h.bindRule (h.foldRule hs _ _ (fun i _ _ => h.fullRule (72+3*i)) _)
  intro s hs
  apply h.bindRule (h.sboxRule hs)
  intro s hs
  apply h.bindRule (h.unpackRule (hs 0))
  intro a ha
  apply h.bindRule (h.unpackRule (hs 1))
  intro b hb
  apply h.bindRule (h.unpackRule (hs 2))
  intro c hc
  exact h.columnRule 0 (triple _ ha hb hc)

end Model
end Solution.PoseidonBN254BLS12381.Baseline.Schedule
