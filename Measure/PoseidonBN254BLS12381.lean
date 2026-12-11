import Solution.PoseidonBN254BLS12381.Baseline
import Clean.Circuit.WitnessGeneration

/-!
Execute the same Poseidon schedule as the BLS12-381 reference circuit a gadget
at a time. Symbolic inputs are numbered first, so the same flattened gadget
and structured witness programs are reused for each invocation. Run with
`lake env lean --run Measure/PoseidonBN254BLS12381.lean` in the Lean project.
-/

namespace Solution.PoseidonBN254BLS12381.Measure

open Baseline Challenge.CostR1CS

variable {n : Nat}

private structure Gadget (n : Nat) where
  flat : List (FlatOperation Host)
  out : Vector Wire n
  count : Count

private def compile (inputCount : Nat) (c : Circuit Host (Vector Wire n)) : Gadget n :=
  let (out, ops) := c inputCount
  ⟨Operations.toFlat ops, out, operationCount ops⟩

private def variableWord (offset : Nat) : Word :=
  Vector.ofFn fun k => .var ⟨offset + k.val⟩

private def split (x : Nat) : Vector Host 4 :=
  Vector.ofFn fun k => (x / 2 ^ (64 * k.val) % 2 ^ 64 : Nat)

private abbrev Run := StateT Count (Except String)

private def Gadget.execute (g : Gadget n) (input : Array Host) : Run (Vector Host n) := do
  let witnesses := FlatOperation.witgen default g.flat input
  let env : ProverEnvironment Host := .fromArray witnesses default
  for op in g.flat do
    match op with
    | .assert e => unless e.eval env.toEnvironment == 0 do throw "unsatisfied R1CS row"
    | .witness _ (.ir ..) => pure ()
    | _ => throw "unsupported operation in baseline"
  modify (· + g.count)
  return g.out.map (Expression.eval env.toEnvironment)

private def runner : Arithmetic Run Host (Vector Host 4) :=
  let unpacking := compile 1 (unpack (.var ⟨0⟩))
  let addition := compile 2 (do return #v[← add (.var ⟨0⟩) (.var ⟨1⟩)])
  let multiplication := compile 8 (do return #v[← mulWords (variableWord 0) (variableWord 4)])
  { const := fun n => (n % ZkGolfPoseidon.modulus : Nat)
    constLimbs := fun n => split (n % ZkGolfPoseidon.modulus)
    unpack := fun x => unpacking.execute #[x]
    add := fun x y => do return (← addition.execute #[x, y])[0]
    mulWords := fun x y => do return (← multiplication.execute (x ++ y).toArray)[0] }

#guard
  let k := Specs.Poseidon.M_t3[0][0]
  let limbs := runner.constLimbs k
  (Fin.foldl 4 (fun acc i => acc + limbs[i].val * 2^(64*i.val)) 0 : Nat) == k % ZkGolfPoseidon.modulus

/-- Run an end-to-end witness and compare its digest against the trusted specification. -/
def check (x y : Nat) : Except String Count := do
  if x ≥ ZkGolfPoseidon.modulus || y ≥ ZkGolfPoseidon.modulus then throw "noncanonical input"
  let (digest, cost) ← (Schedule.run runner x y).run Count.zero
  unless digest.val == ZkGolfPoseidon.hash x y do throw "incorrect digest"
  return cost

end Solution.PoseidonBN254BLS12381.Measure

def main : IO Unit := do
  match Solution.PoseidonBN254BLS12381.Measure.check 1 2 with
  | .ok cost => IO.println s!"Digest matches. {cost.allocations} allocations, {cost.constraints} constraints."
  | .error reason => throw <| IO.userError reason
