import Solution.BabyJubJubScalarMulGF2.Wires
import Solution.BabyJubJubScalarMulGF2.SchoolMulRefinement
import Solution.BabyJubJubScalarMulGF2.FieldLadder

/-! The gate-level run of the algorithm refines its run on field elements. The rules are
proved once for any pair of operation sets related by `Simulates`; the netlist instance
relates each word to the field element whose canonical word it carries. -/

namespace Solution.BabyJubJubScalarMulGF2.Builder
open Binary

open Lean Meta Elab Tactic in
/-- Close `Later a c` by chaining the `Later` hypotheses that `Runs.bind` introduces. -/
elab "later" : tactic => liftMetaFinishingTactic fun goal => do
  let some (a, c) := (← instantiateMVars (← goal.getType)).app2? ``Later
    | throwError "later: the goal is not `Later _ _`"
  let edges ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    match (← instantiateMVars d.type).app2? ``Later with
    | some (x, y) => return acc.push (x, y, d.toExpr)
    | none => return acc
  let rec search (fuel : Nat) (cur pf : Expr) (seen : List Expr) : MetaM (Option Expr) := do
    if cur == c then return some pf
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      for (x, y, h) in edges do
        if x == cur && !seen.contains y then
          if let some p ← search fuel y (← mkAppM ``Later.trans #[pf, h]) (y :: seen) then
            return some p
      return none
  let some pf ← search edges.size a (← mkAppM ``Later.refl #[a]) [a]
    | throwError "later: no chain of `Later` hypotheses reaches the target"
  goal.assign pf

section Generic

variable {S : Type} (R : Array K → Word W → S → Prop)
  (left : ScalarOps M W (Word W)) (right : ScalarOps Id Bool S) (xs : Array K)

/-- Each word operation refines the matching operation of `right` under the stage-stable
relation `R`. -/
structure Simulates : Prop where
  later {t t' : Array K} {a : Word W} {x : S} : R t a x → Later t t' → R t' a x
  literal (t : Array K) (k : Nat) : R t (left.literal k) (right.literal k)
  add {t : Array K} {a b : Word W} {x y : S} : R t a x → R t b y →
    Runs xs t (left.add a b) (fun ws w => R ws w (right.add x y).run)
  sub {t : Array K} {a b : Word W} {x y : S} : R t a x → R t b y →
    Runs xs t (left.sub a b) (fun ws w => R ws w (right.sub x y).run)
  mul {t : Array K} {a b : Word W} {x y : S} : R t a x → R t b y →
    Runs xs t (left.mul a b) (fun ws w => R ws w (right.mul x y).run)
  mulConst (k : Nat) {t : Array K} {a : Word W} {x : S} : R t a x →
    Runs xs t (left.mulConst k a) (fun ws w => R ws w (right.mulConst k x).run)
  double {t : Array K} {a : Word W} {x : S} : R t a x →
    Runs xs t (left.double a) (fun ws w => R ws w (right.double x).run)
  select {t : Array K} {s : W} {c : Bool} {a b : Word W} {x y : S} :
    Represents t s c → R t a x → R t b y →
    Runs xs t (left.select s a b) (fun ws w => R ws w (right.select c x y).run)

def ProjRel (t : Array K) (P : Proj (Word W)) (Q : Proj S) : Prop :=
  R t P.X Q.X ∧ R t P.Y Q.Y ∧ R t P.Z Q.Z

def ExtRel (t : Array K) (P : ExtPt (Word W)) (Q : ExtPt S) : Prop :=
  R t P.X Q.X ∧ R t P.Y Q.Y ∧ R t P.Z Q.Z ∧ R t P.T Q.T

def PairRel (t : Array K) (o : Word W × Word W) (r : S × S) : Prop :=
  R t o.1 r.1 ∧ R t o.2 r.2

/-- The products by the base point refine from stage `t₀` on. -/
structure BaseSim (lb : BaseOps M (Word W)) (rb : BaseOps Id S) (t₀ : Array K) : Prop where
  mulX {t : Array K} {a : Word W} {x : S} : Later t₀ t → R t a x →
    Runs xs t (lb.mulX a) (fun ws w => R ws w (rb.mulX x).run)
  mulY {t : Array K} {a : Word W} {x : S} : Later t₀ t → R t a x →
    Runs xs t (lb.mulY a) (fun ws w => R ws w (rb.mulY x).run)
  mulSum {t : Array K} {a : Word W} {x : S} : Later t₀ t → R t a x →
    Runs xs t (lb.mulSum a) (fun ws w => R ws w (rb.mulSum x).run)
  mulDT {t : Array K} {a : Word W} {x : S} : Later t₀ t → R t a x →
    Runs xs t (lb.mulDT a) (fun ws w => R ws w (rb.mulDT x).run)

variable {R left right xs} (laws : Simulates R left right xs)
include laws

theorem dblRule {t : Array K} {P : Proj (Word W)} {Q : Proj S} (h : ProjRel R t P Q) :
    Runs xs t (dbl left P) (fun ws o => ExtRel R ws o (dbl right Q).run) := by
  obtain ⟨hX, hY, hZ⟩ := h
  unfold dbl
  refine Runs.bind (laws.mul hX hX) ?_
  intro t₁ xx h₁ hxx
  refine Runs.bind (laws.mul (laws.later hY ?_) (laws.later hY ?_)) ?_ <;> try later
  intro t₂ yy h₂ hyy
  refine Runs.bind (laws.mul (laws.later hZ ?_) (laws.later hZ ?_)) ?_ <;> try later
  intro t₃ zz h₃ hzz
  refine Runs.bind (laws.double hzz) ?_
  intro t₄ c h₄ hc
  refine Runs.bind (laws.mulConst coeffA (laws.later hxx ?_)) ?_ <;> try later
  intro t₅ ax h₅ hax
  refine Runs.bind (laws.add (laws.later hX ?_) (laws.later hY ?_)) ?_ <;> try later
  intro t₆ s h₆ hs
  refine Runs.bind (laws.mul hs hs) ?_
  intro t₇ ss h₇ hss
  refine Runs.bind (laws.sub hss (laws.later hxx ?_)) ?_ <;> try later
  intro t₈ e₁ h₈ he₁
  refine Runs.bind (laws.sub he₁ (laws.later hyy ?_)) ?_ <;> try later
  intro t₉ e h₉ he
  refine Runs.bind (laws.add (laws.later hax ?_) (laws.later hyy ?_)) ?_ <;> try later
  intro t₁₀ g h₁₀ hg
  refine Runs.bind (laws.sub hg (laws.later hc ?_)) ?_ <;> try later
  intro t₁₁ f h₁₁ hf
  refine Runs.bind (laws.sub (laws.later hax ?_) (laws.later hyy ?_)) ?_ <;> try later
  intro t₁₂ hh h₁₂ hhh
  refine Runs.bind (laws.mul (laws.later he ?_) (laws.later hf ?_)) ?_ <;> try later
  intro t₁₃ x h₁₃ hx
  refine Runs.bind (laws.mul (laws.later hg ?_) (laws.later hhh ?_)) ?_ <;> try later
  intro t₁₄ y h₁₄ hy
  refine Runs.bind (laws.mul (laws.later hf ?_) (laws.later hg ?_)) ?_ <;> try later
  intro t₁₅ z h₁₅ hz
  refine Runs.bind (laws.mul (laws.later he ?_) (laws.later hhh ?_)) ?_ <;> try later
  intro t₁₆ tt h₁₆ htt
  exact Runs.pure fun _ hw => ⟨laws.later hx (by later), laws.later hy (by later),
    laws.later hz (by later), laws.later htt hw⟩

theorem maddRule {t₀ t : Array K} {lb : BaseOps M (Word W)} {rb : BaseOps Id S}
    (hb : BaseSim R xs lb rb t₀) (h₀ : Later t₀ t) {P : ExtPt (Word W)} {Q : ExtPt S}
    (h : ExtRel R t P Q) :
    Runs xs t (madd left lb P) (fun ws o => ProjRel R ws o (madd right rb Q).run) := by
  obtain ⟨hX, hY, hZ, hT⟩ := h
  unfold madd
  refine Runs.bind (hb.mulX h₀ hX) ?_
  intro t₁ a h₁ ha
  refine Runs.bind (hb.mulY ?_ (laws.later hY ?_)) ?_ <;> try later
  intro t₂ b h₂ hb'
  refine Runs.bind (hb.mulDT ?_ (laws.later hT ?_)) ?_ <;> try later
  intro t₃ c h₃ hc
  refine Runs.bind (laws.add (laws.later hX ?_) (laws.later hY ?_)) ?_ <;> try later
  intro t₄ s h₄ hs
  refine Runs.bind (hb.mulSum ?_ hs) ?_ <;> try later
  intro t₅ e₀ h₅ he₀
  refine Runs.bind (laws.sub he₀ (laws.later ha ?_)) ?_ <;> try later
  intro t₆ e₁ h₆ he₁
  refine Runs.bind (laws.sub he₁ (laws.later hb' ?_)) ?_ <;> try later
  intro t₇ e h₇ he
  refine Runs.bind (laws.sub (laws.later hZ ?_) (laws.later hc ?_)) ?_ <;> try later
  intro t₈ f h₈ hf
  refine Runs.bind (laws.add (laws.later hZ ?_) (laws.later hc ?_)) ?_ <;> try later
  intro t₉ g h₉ hg
  refine Runs.bind (laws.mulConst coeffA (laws.later ha ?_)) ?_ <;> try later
  intro t₁₀ aa h₁₀ haa
  refine Runs.bind (laws.sub (laws.later hb' ?_) haa) ?_ <;> try later
  intro t₁₁ hh h₁₁ hhh
  refine Runs.bind (laws.mul (laws.later he ?_) (laws.later hf ?_)) ?_ <;> try later
  intro t₁₂ x h₁₂ hx
  refine Runs.bind (laws.mul (laws.later hg ?_) (laws.later hhh ?_)) ?_ <;> try later
  intro t₁₃ y h₁₃ hy
  refine Runs.bind (laws.mul (laws.later hf ?_) (laws.later hg ?_)) ?_ <;> try later
  intro t₁₄ z h₁₄ hz
  exact Runs.pure fun _ hw => ⟨laws.later hx (by later), laws.later hy (by later),
    laws.later hz hw⟩

theorem ladderStepRule {t₀ t : Array K} {lb : BaseOps M (Word W)} {rb : BaseOps Id S}
    (hb : BaseSim R xs lb rb t₀) (h₀ : Later t₀ t) {bw : W} {bb : Bool}
    (hbit : Represents t bw bb) {P : Proj (Word W)} {Q : Proj S} (h : ProjRel R t P Q) :
    Runs xs t (ladderStep left lb bw P)
      (fun ws o => ProjRel R ws o (ladderStep right rb bb Q).run) := by
  unfold ladderStep
  refine Runs.bind (dblRule laws h) ?_
  intro t₁ D h₁ hD
  refine Runs.bind (maddRule laws hb ?_ hD) ?_ <;> try later
  intro t₂ Sm h₂ hS
  obtain ⟨hDX, hDY, hDZ, -⟩ := hD
  obtain ⟨hSX, hSY, hSZ⟩ := hS
  refine Runs.bind (laws.select (hbit.later ?_) hSX (laws.later hDX ?_)) ?_ <;> try later
  intro t₃ x h₃ hx
  refine Runs.bind (laws.select (hbit.later ?_) (laws.later hSY ?_) (laws.later hDY ?_)) ?_ <;>
    try later
  intro t₄ y h₄ hy
  refine Runs.bind (laws.select (hbit.later ?_) (laws.later hSZ ?_) (laws.later hDZ ?_)) ?_ <;>
    try later
  intro t₅ z h₅ hz
  exact Runs.pure fun _ hw => ⟨laws.later hx (by later), laws.later hy (by later),
    laws.later hz hw⟩

theorem ladderRule {t₀ : Array K} {lb : BaseOps M (Word W)} {rb : BaseOps Id S}
    (hb : BaseSim R xs lb rb t₀) (bw : Nat → W) (bb : Nat → Bool)
    (hbits : ∀ i, Represents t₀ (bw i) (bb i)) :
    ∀ (is : List Nat) {t : Array K}, Later t₀ t → ∀ {P : Proj (Word W)} {Q : Proj S},
      ProjRel R t P Q →
      Runs xs t (ladder left lb bw is P) (fun ws o => ProjRel R ws o (ladder right rb bb is Q).run)
  | [], _, _, _, _, h => Runs.pure fun _ hw =>
      ⟨laws.later h.1 hw, laws.later h.2.1 hw, laws.later h.2.2 hw⟩
  | i :: is, t, h₀, P, Q, h => by
    rw [ladder, ladder]
    refine Runs.bind (ladderStepRule laws hb h₀ ((hbits i).later h₀) h) ?_
    intro t₁ acc h₁ hacc
    exact ladderRule hb bw bb hbits is (h₀.trans h₁) hacc

theorem powChainRule {t₀ : Array K} {zw : Word W} {zs : S} (hz : R t₀ zw zs) :
    ∀ (bs : List Bool) {t : Array K}, Later t₀ t → ∀ {a : Word W} {x : S}, R t a x →
      Runs xs t (powChain left zw bs a) (fun ws o => R ws o (powChain right zs bs x).run)
  | [], _, _, _, _, h => Runs.pure fun _ hw => laws.later h hw
  | false :: bs, t, h₀, a, x, h => by
    rw [powChain, powChain]
    refine Runs.bind (laws.mul h h) ?_
    intro t₁ sq h₁ hsq
    exact powChainRule hz bs (h₀.trans h₁) hsq
  | true :: bs, t, h₀, a, x, h => by
    rw [powChain, powChain]
    refine Runs.bind (laws.mul h h) ?_
    intro t₁ sq h₁ hsq
    refine Runs.bind (laws.mul hsq (laws.later hz ?_)) ?_ <;> try later
    intro t₂ next h₂ hnext
    exact powChainRule hz bs ((h₀.trans h₁).trans h₂) hnext

theorem affineRule (bs : List Bool) {t : Array K} {P : Proj (Word W)} {Q : Proj S}
    (h : ProjRel R t P Q) :
    Runs xs t (affine left bs P) (fun ws o => PairRel R ws o (affine right bs Q).run) := by
  obtain ⟨hX, hY, hZ⟩ := h
  unfold affine
  refine Runs.bind (powChainRule laws hZ bs (Later.refl _) hZ) ?_
  intro t₁ zinv h₁ hzinv
  refine Runs.bind (laws.mul (laws.later hX ?_) hzinv) ?_ <;> try later
  intro t₂ x h₂ hx
  refine Runs.bind (laws.mul (laws.later hY ?_) (laws.later hzinv ?_)) ?_ <;> try later
  intro t₃ y h₃ hy
  exact Runs.pure fun _ hw => ⟨laws.later hx (by later), laws.later hy hw⟩

theorem scalarMulWithRule (is : List Nat) (bs : List Bool) {t₀ : Array K}
    {lb : BaseOps M (Word W)} {rb : BaseOps Id S} (hb : BaseSim R xs lb rb t₀)
    (bw : Nat → W) (bb : Nat → Bool) (hbits : ∀ i, Represents t₀ (bw i) (bb i)) :
    Runs xs t₀ (scalarMulWith left is bs lb bw)
      (fun ws o => PairRel R ws o (scalarMulWith right is bs rb bb).run) := by
  unfold scalarMulWith
  refine Runs.bind (ladderRule laws hb bw bb hbits is (Later.refl _)
    (Q := ⟨right.literal 0, right.literal 1, right.literal 1⟩)
    ⟨laws.literal _ 0, laws.literal _ 1, laws.literal _ 1⟩) ?_
  intro t₁ acc h₁ hacc
  exact affineRule laws bs hacc

theorem varBaseSim {t₀ : Array K} {x y sum dxy : Word W} {x' y' sum' dxy' : S}
    (hx : R t₀ x x') (hy : R t₀ y y') (hs : R t₀ sum sum') (hd : R t₀ dxy dxy') :
    BaseSim R xs (varBase left x y sum dxy) (varBase right x' y' sum' dxy') t₀ where
  mulX h ha := laws.mul ha (laws.later hx h)
  mulY h ha := laws.mul ha (laws.later hy h)
  mulSum h ha := laws.mul ha (laws.later hs h)
  mulDT h ha := laws.mul ha (laws.later hd h)

theorem scalarMulVarRule (is : List Nat) (bs : List Bool) {t : Array K} (bw : Nat → W)
    (bb : Nat → Bool) (hbits : ∀ i, Represents t (bw i) (bb i)) {x y : Word W} {x' y' : S}
    (hx : R t x x') (hy : R t y y') :
    Runs xs t (scalarMulVar left is bs bw x y)
      (fun ws o => PairRel R ws o (scalarMulVar right is bs bb x' y').run) := by
  unfold scalarMulVar
  refine Runs.bind (laws.mul hx hy) ?_
  intro t₁ xy h₁ hxy
  refine Runs.bind (laws.mulConst coeffD hxy) ?_
  intro t₂ dxy h₂ hdxy
  refine Runs.bind (laws.add (laws.later hx ?_) (laws.later hy ?_)) ?_ <;> try later
  intro t₃ sum h₃ hsum
  exact scalarMulWithRule laws is bs
    (varBaseSim laws (laws.later hx (by later)) (laws.later hy (by later)) hsum
      (laws.later hdxy h₃))
    bw bb (fun i => (hbits i).later (by later))

end Generic

/-- A word carries the canonical encoding of a field element. -/
abbrev WordEnc (t : Array K) (a : Word W) (x : Fq) : Prop := WordRep t a (enc x)

theorem wordSimulates (xs : Array K) :
    Simulates WordEnc (wordOps (gates xs.size)) fieldOps xs where
  later h ht := wordLater h ht
  literal t k := by
    change WordRep t (literal (gates xs.size) (k % modulus)) (enc (k : Fq))
    rw [← literal_enc]
    exact literalRule xs t _
  add ha hb := by
    have h := modAddRule (xs := xs) ha hb
    rw [modAdd_enc] at h
    exact h
  sub ha hb := by
    have h := modSubRule (xs := xs) ha hb
    rw [modSub_enc] at h
    exact h
  mul ha hb := by
    have h := mulSchoolRule (xs := xs) ha hb
    rw [mulSchool_enc] at h
    exact h
  mulConst k _ _ _ ha := by
    have h := windowMulConstRule (xs := xs) k ha
    rw [windowMulConst_enc] at h
    exact h
  double ha := by
    have h := doubleRule (xs := xs) ha
    rw [double_enc] at h
    exact h
  select hs ha hb := by
    have h := selectRule (xs := xs) hs ha hb
    rw [select_enc] at h
    exact h

open Challenge.F2Bits in
/-- The kernel reduces a projection by evaluating its argument, so the coordinates of a
concrete netlist and of the spec's point are only compared here, where both are variables. -/
theorem decode_pair {ws : Array K} {L : Word W × Word W} {R : Specs.BabyJubJub.Point}
    (h : PairRel WordEnc ws L (R.x, R.y)) :
    toNat (N := Specs.BabyJubJub.scalarBits) (L.1.map (Compiler.Linear.value ws)) = R.x.val ∧
    toNat (N := Specs.BabyJubJub.scalarBits) (L.2.map (Compiler.Linear.value ws)) = R.y.val :=
  ⟨toNat_decode h.1, toNat_decode h.2⟩

end Solution.BabyJubJubScalarMulGF2.Builder
