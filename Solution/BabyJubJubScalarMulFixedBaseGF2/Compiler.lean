import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Compiler

open Challenge.CostR1CS Challenge.WitgenIR

variable {K : Type} [FiniteField K]

/-- Affine combinations are carried directly on either side of a rank-one row.
Wire indices refer to the input array followed by the products in execution order. -/
inductive Linear (K : Type) where
  | wire (i : Nat)
  | const (k : K)
  | add (a b : Linear K)
  | scale (k : K) (a : Linear K)
deriving Inhabited

abbrev Gate (K : Type) := Linear K × Linear K

def Linear.value (ws : Array K) : Linear K → K
  | .wire i => ws[i]?.getD 0
  | .const k => k
  | .add a b => a.value ws + b.value ws
  | .scale k a => k * a.value ws

def Linear.term (ws : Array (Expression K)) : Linear K → Expression K
  | .wire i => ws[i]?.getD 0
  | .const k => .const k
  | .add a b => a.term ws + b.term ws
  | .scale k a => k * a.term ws

theorem Linear.eval_term (a : Linear K) (env : Environment K) (ws : Array (Expression K)) :
    (a.term ws).eval env = a.value (ws.map (Expression.eval env)) := by
  induction a with
  | wire i =>
    simp only [Linear.term, Linear.value, Array.getElem?_map]
    cases ws[i]? <;> rfl
  | const k => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | scale k a ha => exact congrArg (k * ·) ha

theorem Linear.term_affine (a : Linear K) {ws : Array (Expression K)}
    (h : ∀ w ∈ ws, Affine w) : Affine (a.term ws) := by
  induction a with
  | wire i =>
    simp only [Linear.term]
    by_cases hi : i < ws.size
    · simpa [hi] using h ws[i] (Array.getElem_mem hi)
    · simpa [hi] using (Affine.zero (F := K))
  | const k => exact Affine.const k
  | add a b ha hb => exact ha.add hb
  | scale k a ha => exact ha.fconst_mul k

/-- Execute the same list on field elements. -/
def execute : List (Gate K) → Array K → Array K
  | [], ws => ws
  | g :: gs, ws => execute gs (ws.push (g.1.value ws * g.2.value ws))

/-- Compile each product to a structured witness and a single R1CS constraint. -/
def compile : List (Gate K) → Array (Expression K) → Circuit K (Array (Expression K))
  | [], ws => pure ws
  | g :: gs, ws => fun n =>
    let product := g.1.term ws * g.2.term ws
    let w : Expression K := .var ⟨n⟩
    let (out, ops) := compile gs (ws.push w) (n + 1)
    (out, .witness 1 (.ofFExpr (.expr product)) :: .assert (w - product) :: ops)

theorem cost (gs : List (Gate K)) (ws : Array (Expression K)) :
    CostIs (compile gs ws) ⟨gs.length, gs.length⟩ := by
  intro n
  induction gs generalizing ws n with
  | nil => rfl
  | cons g gs ih =>
    change (⟨1, 0⟩ : Count) + (⟨0, 1⟩ + operationCount ((compile gs _).operations (n+1))) = _
    rw [ih]
    change Count.mk (1 + (0 + gs.length)) (0 + (1 + gs.length)) = _
    simp [Nat.add_comm]

theorem usesIR (gs : List (Gate K)) (ws : Array (Expression K)) :
    UsesIRCirc (compile gs ws) := by
  intro n
  induction gs generalizing ws n with
  | nil => trivial
  | cons g gs ih => exact ⟨trivial, ih _ _⟩

theorem rankOne (gs : List (Gate K)) (ws : Array (Expression K)) (h : ∀ w ∈ ws, Affine w) :
    IsR1CSCirc (compile gs ws) := by
  intro n
  induction gs generalizing ws n with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨isR1CSRow_sub_mul (Affine.var _) (g.1.term_affine h) (g.2.term_affine h), ih _ ?_ _⟩
    simpa [Array.mem_push] using fun w (hw : w ∈ ws ∨ w = Expression.var ⟨n⟩) =>
      hw.elim (h w) (fun heq => heq ▸ Affine.var _)

theorem output_affine (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat)
    (h : ∀ w ∈ ws, Affine w) : ∀ w ∈ (compile gs ws).output n, Affine w := by
  induction gs generalizing ws n with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    simpa [Array.mem_push] using fun w (hw : w ∈ ws ∨ w = Expression.var ⟨n⟩) =>
      hw.elim (h w) (fun heq => heq ▸ Affine.var _)

theorem sound (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat)
    (env : Environment K) (h : ConstraintsHold.Soundness env ((compile gs ws).operations n)) :
    ((compile gs ws).output n).map (Expression.eval env) =
      execute gs (ws.map (Expression.eval env)) := by
  induction gs generalizing ws n with
  | nil => rfl
  | cons g gs ih =>
    have hrow : env.get n = (g.1.term ws).eval env * (g.2.term ws).eval env :=
      by
        have hrow := h.2.1
        change (var ⟨n⟩ - g.1.term ws * g.2.term ws).eval env = 0 at hrow
        rw [eval_sub, sub_eq_zero] at hrow
        exact hrow
    rw [g.1.eval_term, g.2.eval_term] at hrow
    change ((compile gs _).output (n+1)).map _ = execute gs _
    rw [ih _ _ h.2.2, Array.map_push]
    simp only [Expression.eval, hrow]

theorem complete (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat)
    (env : ProverEnvironment K)
    (h : env.UsesLocalWitnessesCompleteness n ((compile gs ws).operations n)) :
    ConstraintsHold.Completeness env ((compile gs ws).operations n) := by
  induction gs generalizing ws n with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨trivial, ?_, ih _ _ h.2⟩
    have hw := h.1 0
    change (var ⟨n⟩ - g.1.term ws * g.2.term ws).eval env.toEnvironment = 0
    rw [eval_sub, sub_eq_zero]
    change env.get n = _
    simpa [Witgen.WitgenIR.eval_ofFExpr_expr] using hw

theorem computable (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat)
    (h : ProverEnvironment.OnlyAccessedBelow n fun env : ProverEnvironment K =>
      ws.map (Expression.eval env.toEnvironment)) :
    (compile gs ws).ComputableWitnesses n := by
  induction gs generalizing n ws with
  | nil => intro _ _; trivial
  | cons g gs ih =>
    intro env env'
    refine ⟨?_, trivial, ?_⟩
    · intro hagree
      have heq : (g.1.term ws).eval env.toEnvironment * (g.2.term ws).eval env.toEnvironment =
        (g.1.term ws).eval env'.toEnvironment * (g.2.term ws).eval env'.toEnvironment := by
        simp only [Linear.eval_term, h env env' hagree]
      have heq' : (g.1.term ws * g.2.term ws).eval env.toEnvironment =
        (g.1.term ws * g.2.term ws).eval env'.toEnvironment := heq
      rw [Witgen.WitgenIR.eval_ofFExpr_expr, Witgen.WitgenIR.eval_ofFExpr_expr, heq']
    · have h' : ProverEnvironment.OnlyAccessedBelow (n+1) fun env : ProverEnvironment K =>
          (ws.push (.var ⟨n⟩)).map (Expression.eval env.toEnvironment) := by
        intro e e' he
        simp only [Array.map_push]
        apply congrArg₂ Array.push
        · exact h e e' (fun i hi => he i (by omega))
        · exact he n (by omega)
      change Operations.ComputableWitnesses ((compile gs _).operations (n+1)) (1+n) env env'
      rw [Nat.one_add]
      exact ih _ _ h' env env'

theorem localLength (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat) :
    (compile gs ws).localLength n = gs.length := by
  induction gs generalizing ws n with
  | nil => rfl
  | cons g gs ih =>
    change 1 + (compile gs _).localLength (n+1) = _
    rw [ih, List.length_cons, Nat.add_comm]

theorem consistent (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat) :
    ((compile gs ws).operations n).SubcircuitsConsistent n := by
  induction gs generalizing n ws with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨trivial, trivial, ?_⟩
    change Operations.SubcircuitsConsistent (1+n) ((compile gs _).operations (n+1))
    rw [Nat.one_add]
    exact ih _ _

theorem requirements (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat)
    (env : Environment K) : Operations.Requirements env ((compile gs ws).operations n) := by
  induction gs generalizing n ws with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, trivial, ih _ _⟩

theorem channelFacts (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat) :
    let ops := (compile gs ws).operations n
    ops.shallowInteractions = [] ∧ ops.subcircuits = [] ∧
      ops.subcircuitChannelsWithRequirements = [] ∧ ops.subcircuitChannelsWithGuarantees = [] ∧
      ops.shallowChannels = [] := by
  induction gs generalizing n ws with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih _ _

theorem channelsLawful (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat) :
    ((compile gs ws).operations n).ChannelsLawful [] := by
  obtain ⟨hi, hs, _, hg, _⟩ := channelFacts gs ws n
  simp [Operations.ChannelsLawful, Operations.SubcircuitChannelsLawful,
    Operations.inChannelsOrGuarantees_iff_forall_mem, hi, hs, hg]

theorem requirementsChannelsLawful (gs : List (Gate K)) (ws : Array (Expression K)) (n : Nat) :
    ((compile gs ws).operations n).RequirementsChannelsLawful [] [] := by
  obtain ⟨hi, _, hr, _, hc⟩ := channelFacts gs ws n
  simp [Operations.RequirementsChannelsLawful, hc,
    Operations.inChannelsOrRequirements_iff_forall_mem, hi, hr]

end Solution.BabyJubJubScalarMulFixedBaseGF2.Compiler
