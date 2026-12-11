import Solution.BabyJubJubScalarMulFixedBaseGF2.Compiler

/-! A closed gate list and its output wires form a circuit for any provable input and output
types. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Netlist

open Challenge.CostR1CS

variable {K : Type} [FiniteField K] {Input Output : TypeMap} [ProvableType Input]
  [ProvableType Output] (gs : List (Compiler.Gate K))
  (out : Vector (Compiler.Linear K) (size Output))

def inputs (input : Var Input K) : Array (Expression K) :=
  (toElements (M := Input) input).toArray

def circuit (input : Var Input K) : Circuit K (Var Output K) := fun n =>
  let (ws, ops) := Compiler.compile gs (inputs input) n
  (fromElements (M := Output) (out.map (Compiler.Linear.term ws)), ops)

instance elaborated : ElaboratedCircuit K Input Output (circuit gs out) where
  localLength _ := gs.length
  localLength_eq input n := Compiler.localLength gs (inputs input) n
  subcircuitsConsistent input n := Compiler.consistent gs (inputs input) n
  channelsLawful input n := Compiler.channelsLawful gs (inputs input) n

def result (input : Input K) : Vector K (size Output) :=
  out.map (Compiler.Linear.value (Compiler.execute gs (toElements input).toArray))

theorem sound (Assumptions : Input K → ProverData K → Prop) :
    GeneralFormalCircuit.Soundness K (circuit gs out) Assumptions
      (fun input o _ => o = fromElements (M := Output) (result gs out input)) := by
  intro n env inputVar input hi _ hh
  refine ⟨?_, Compiler.requirements _ _ _ _⟩
  have h := Compiler.sound gs (inputs inputVar) n env hh
  have hi' := congrArg (fun a : Input K => (toElements a).toArray) hi
  rw [ProvableType.toElements_eval] at hi'
  change (inputs inputVar).map (Expression.eval env) = (toElements input).toArray at hi'
  rw [hi'] at h
  change eval env (fromElements (M := Output) (out.map (Compiler.Linear.term
    ((Compiler.compile gs (inputs inputVar)).output n))) : Output (Expression K)) = _
  rw [ProvableType.eval_fromElements]
  congr 1
  ext i hi
  simp only [result, Vector.getElem_map, Compiler.Linear.eval_term, h]

/-- Every product witness is the product it is constrained to, so any honest prover passes. -/
theorem complete (ProverAssumptions : Input K → ProverData K → ProverHint K → Prop)
    (ProverSpec : Input K → Output K → ProverHint K → Prop)
    (hspec : ∀ i o h, ProverSpec i o h) :
    GeneralFormalCircuit.Completeness K (circuit gs out) ProverAssumptions ProverSpec := by
  intro n env inputs h _ _ _
  exact ⟨Compiler.complete _ _ _ _ h, hspec _ _ _⟩

theorem cost : circuitCost (circuit (Input := Input) gs out) ⟨gs.length, gs.length⟩ :=
  fun input n => Compiler.cost gs (inputs input) n

theorem ir : Challenge.WitgenIR.witgenIsIR (circuit (Input := Input) gs out) :=
  fun input n => Compiler.usesIR gs (inputs input) n

theorem r1cs : isR1CS (circuit (Input := Input) gs out) := by
  intro input hin
  have ha : ∀ w ∈ inputs input, Affine w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hw
    exact hin i (by simpa [inputs] using hi)
  refine ⟨Compiler.rankOne gs (inputs input) ha, ?_⟩
  intro n i hi
  change Affine ((toElements (fromElements (M := Output) (out.map (Compiler.Linear.term
    ((Compiler.compile gs (inputs input)).output n))) : Output (Expression K)))[i])
  simp only [ProvableType.toElements_fromElements]
  rw [Vector.getElem_map]
  exact Compiler.Linear.term_affine _ (Compiler.output_affine gs (inputs input) n ha)

theorem computable (n : Nat) (input : Var Input K)
    (h : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment K => eval env input)) :
    (circuit gs out input).ComputableWitnesses n := by
  apply Compiler.computable gs (inputs input) n
  intro env env' hagree
  have hi := congrArg (fun x : Input K => (toElements x).toArray) (h env env' hagree)
  change (inputs input).map (Expression.eval env.toEnvironment) =
    (inputs input).map (Expression.eval env'.toEnvironment)
  simpa only [inputs, CircuitType.eval_var_prover_to_verifier, ProvableType.toElements_eval,
    Vector.toArray_map] using hi

theorem channels (input : Var Input K) (n : Nat) :
    ((circuit gs out input).operations n).RequirementsChannelsLawful [] [] :=
  Compiler.requirementsChannelsLawful gs (inputs input) n

end Solution.BabyJubJubScalarMulFixedBaseGF2.Netlist
