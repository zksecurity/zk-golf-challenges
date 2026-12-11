import Solution.BabyJubJubScalarMulFixedBaseBLS12381.ScheduleProof

/-! A Hoare-style reading of the schedule: any implementation whose operations respect the
packed, limb and bit representations computes the field model, hence `mul`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Schedule

open Specs.BabyJubJub (Fq Point)
variable {m : Type → Type} [Monad m] {B W L : Type} {g : Arithmetic m B W L}

/-- A postcondition interpreter together with one rule per operation. -/
structure Model (g : Arithmetic m B W L) where
  judge : {α : Type} → m α → (α → Prop) → Prop
  pureRule : ∀ {α : Type} {a : α} {p : α → Prop}, p a → judge (pure a) p
  bindRule : ∀ {α β : Type} {f : m α} {k : α → m β} {p : α → Prop} {q : β → Prop},
    judge f p → (∀ a, p a → judge (k a) q) → judge (f >>= k) q
  bit : B → Bool → Prop
  wire : W → Fq → Prop
  limbs : L → Fq → Prop
  constRule : ∀ k, wire (g.const k) k
  constLimbsRule : ∀ k, limbs (g.constLimbs k) k
  packRule : ∀ {x a}, limbs x a → wire (g.pack x) a
  addRule : ∀ {x y a b}, wire x a → wire y b → judge (g.add x y) (fun z => wire z (a + b))
  subRule : ∀ {x y a b}, wire x a → wire y b → judge (g.sub x y) (fun z => wire z (a - b))
  mulRule : ∀ {x y a b}, limbs x a → limbs y b → judge (g.mul x y) (fun z => limbs z (a * b))
  divRule : ∀ {x y a b}, wire x a → wire y b → judge (g.div x y) (fun z => limbs z (a * b⁻¹))
  selectRule : ∀ {c β x y a b}, bit c β → limbs x a → limbs y b →
    judge (g.select c x y) (fun z => limbs z (if β then a else b))

namespace Model
variable (h : Model g)

/-- Both coordinates of a limb point. -/
def point (P : L × L) (v : Fq × Fq) : Prop := h.limbs P.1 v.1 ∧ h.limbs P.2 v.2

theorem edwardsAddRule {P Q : L × L} {u v : Fq × Fq} (hP : h.point P u) (hQ : h.point Q v) :
    h.judge (edwardsAdd g P Q) (fun R => h.point R (edwardsAdd fieldArithmetic u v).run) := by
  unfold edwardsAdd
  apply h.bindRule (h.mulRule hP.1 hQ.2)
  intro beta hbeta
  apply h.bindRule (h.mulRule hP.2 hQ.1)
  intro gamma hgamma
  apply h.bindRule (h.mulRule hP.1 hQ.1)
  intro xx hxx
  apply h.bindRule (h.mulRule hP.2 hQ.2)
  intro yy hyy
  apply h.bindRule (h.mulRule hxx hyy)
  intro tau htau
  apply h.bindRule (h.mulRule htau (h.constLimbsRule _))
  intro dtau hdtau
  apply h.bindRule (h.mulRule hxx (h.constLimbsRule _))
  intro axx haxx
  apply h.bindRule (h.addRule (h.packRule hbeta) (h.packRule hgamma))
  intro num1 hnum1
  apply h.bindRule (h.addRule (h.constRule _) (h.packRule hdtau))
  intro den1 hden1
  apply h.bindRule (h.subRule (h.packRule hyy) (h.packRule haxx))
  intro num2 hnum2
  apply h.bindRule (h.subRule (h.constRule _) (h.packRule hdtau))
  intro den2 hden2
  apply h.bindRule (h.divRule hnum1 hden1)
  intro x hx
  apply h.bindRule (h.divRule hnum2 hden2)
  intro y hy
  exact h.pureRule ⟨hx, hy⟩

theorem edwardsDoubleRule {P : L × L} {u : Fq × Fq} (hP : h.point P u) :
    h.judge (edwardsDouble g P) (fun R => h.point R (edwardsDouble fieldArithmetic u).run) := by
  unfold edwardsDouble
  apply h.bindRule (h.mulRule hP.1 hP.2)
  intro beta hbeta
  apply h.bindRule (h.mulRule hP.1 hP.1)
  intro xx hxx
  apply h.bindRule (h.mulRule hP.2 hP.2)
  intro yy hyy
  apply h.bindRule (h.mulRule hxx hyy)
  intro tau htau
  apply h.bindRule (h.mulRule htau (h.constLimbsRule _))
  intro dtau hdtau
  apply h.bindRule (h.mulRule hxx (h.constLimbsRule _))
  intro axx haxx
  apply h.bindRule (h.addRule (h.packRule hbeta) (h.packRule hbeta))
  intro num1 hnum1
  apply h.bindRule (h.addRule (h.constRule _) (h.packRule hdtau))
  intro den1 hden1
  apply h.bindRule (h.subRule (h.packRule hyy) (h.packRule haxx))
  intro num2 hnum2
  apply h.bindRule (h.subRule (h.constRule _) (h.packRule hdtau))
  intro den2 hden2
  apply h.bindRule (h.divRule hnum1 hden1)
  intro x hx
  apply h.bindRule (h.divRule hnum2 hden2)
  intro y hy
  exact h.pureRule ⟨hx, hy⟩

attribute [local irreducible] edwardsAdd edwardsDouble

theorem stepRule {P acc : L × L} {u v : Fq × Fq} {c : B} {β : Bool} (hP : h.point P u)
    (hacc : h.point acc v) (hc : h.bit c β) :
    h.judge (step g P acc c) (fun R => h.point R (step fieldArithmetic u v β).run) := by
  unfold step
  apply h.bindRule (h.edwardsDoubleRule hacc)
  intro D hD
  apply h.bindRule (h.edwardsAddRule hD hP)
  intro S hS
  apply h.bindRule (h.selectRule hc hS.1 hD.1)
  intro x hx
  apply h.bindRule (h.selectRule hc hS.2 hD.2)
  intro y hy
  exact h.pureRule ⟨hx, hy⟩

attribute [local irreducible] step

theorem foldRule {P : L × L} {u : Fq × Fq} (hP : h.point P u) :
    ∀ (cs : List B) (βs : List Bool), List.Forall₂ h.bit cs βs →
      ∀ {acc : L × L} {v : Fq × Fq}, h.point acc v →
        h.judge (cs.foldlM (fun a c => step g P a c) acc)
          (fun R => h.point R (βs.foldlM (m := Id) (fun a b => step fieldArithmetic u a b) v).run)
  | [], [], .nil, _, _, hacc => h.pureRule hacc
  | _ :: cs, _ :: βs, .cons hc hcs, _, _, hacc => by
    rw [List.foldlM_cons]
    exact h.bindRule (h.stepRule hP hacc hc) fun R hR => foldRule hP cs βs hcs hR

/-- The circuit run over bits representing `βs` computes the field run over `βs`. -/
theorem runRule {P : L × L} {u : Fq × Fq} (hP : h.point P u) {cs : List B} {βs : List Bool}
    (hcs : List.Forall₂ h.bit cs βs) :
    h.judge (run g cs P) (fun R => h.point R (run fieldArithmetic βs u).run) :=
  h.foldRule hP cs βs hcs ⟨h.constLimbsRule 0, h.constLimbsRule 1⟩

end Model
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Schedule
