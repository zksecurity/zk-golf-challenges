import Solution.BabyJubJubScalarMulBLS12381.Main
import Clean.Circuit.WitnessGeneration
import Std.Data.HashMap

/-!
Replay the BLS12-381 BabyJubJub reference circuit a gadget at a time. Each primitive is
compiled once on symbolic inputs; every call runs `FlatOperation.witgen` on concrete inputs,
checks every R1CS row of that call and adds its cost. `main` replays one double-and-add step,
not the 254 of a full run, which would take about 50 minutes in the interpreter. Run with
`lake env lean --run Measure/BabyJubJubScalarMulBLS12381.lean`.
-/

namespace Solution.BabyJubJubScalarMulBLS12381.Measure

open Baseline Challenge.CostR1CS
open Specs.BabyJubJub (Point Fq base8)

private abbrev Limbs := Vector Host 4

private structure Gadget (n : Nat) where
  name : String
  flat : List (FlatOperation Host)
  out : Vector Wire n
  count : Count

variable {n : Nat}

private def compile (name : String) (inputs : Nat) (c : Circuit Host (Vector Wire n)) :
    Gadget n :=
  let (out, ops) := c inputs
  ⟨name, Operations.toFlat ops, out, operationCount ops⟩

/-- Witness programs given as Lean closures rather than IR. -/
private def Gadget.natives (g : Gadget n) : Nat :=
  g.flat.countP fun | .witness _ (.native _) => true | _ => false

private structure Tally where
  count : Count := Count.zero
  /-- Calls and nanoseconds per gadget. -/
  time : Std.HashMap String (Nat × Nat) := {}

private abbrev Run := StateT Tally IO

private def Gadget.execute (g : Gadget n) (input : Array Host) : Run (Vector Host n) := do
  let start ← IO.monoNanosNow
  let env : ProverEnvironment Host := .fromArray (FlatOperation.witgen default g.flat input) default
  for op in g.flat do
    match op with
    | .assert e =>
      unless e.eval env.toEnvironment == 0 do
        throw <| IO.userError s!"{g.name}: unsatisfied R1CS row"
    | .witness .. => pure ()
    | _ => throw <| IO.userError s!"{g.name}: unexpected lookup or interaction"
  let out := g.out.map (Expression.eval env.toEnvironment)
  let stop ← IO.monoNanosNow
  modify fun t =>
    let (calls, nanos) := t.time.getD g.name (0, 0)
    { count := t.count + g.count, time := t.time.insert g.name (calls + 1, nanos + (stop - start)) }
  return out

private structure Primitives where
  add : Gadget 1
  sub : Gadget 1
  mul : Gadget 4
  div : Gadget 4
  select : Gadget 4
  unpack : Gadget 4
  bits : Gadget 254

private def Gadget.row (g : Gadget n) : String × Count × Nat := (g.name, g.count, g.natives)

private def Primitives.rows (g : Primitives) : List (String × Count × Nat) :=
  [g.add.row, g.sub.row, g.mul.row, g.div.row, g.select.row, g.unpack.row, g.bits.row]

private def variableWord (offset : Nat) : Word := Vector.ofFn fun k => .var ⟨offset + k.val⟩

private def compileAll (_ : Unit) : Primitives where
  add := compile "add" 2 (do return #v[← arithmetic.add (.var ⟨0⟩) (.var ⟨1⟩)])
  sub := compile "sub" 2 (do return #v[← arithmetic.sub (.var ⟨0⟩) (.var ⟨1⟩)])
  mul := compile "mul" 8 (arithmetic.mul (variableWord 0) (variableWord 4))
  div := compile "div" 2 (Baseline.div (.var ⟨0⟩) (.var ⟨1⟩))
  select := compile "select" 9 (arithmetic.select (.var ⟨0⟩) (variableWord 1) (variableWord 5))
  unpack := compile "unpack" 1 (unpack (.var ⟨0⟩))
  bits := compile "toBits" 1 (Gadgets.toBits 254 (by decide) (.var ⟨0⟩))

private def env0 : Environment Host := (ProverEnvironment.fromArray #[] default).toEnvironment

/-- Canonical limbs of a residue: the circuit's constant limbs, evaluated. -/
private def limbsOf (n : Nat) : Limbs := (arithmetic.constLimbs n).map (Expression.eval env0)

private def packed (x : Limbs) : Host := (arithmetic.pack (x.map .const)).eval env0

#guard packed (limbsOf base8.x.val) == (base8.x.val : Host)

private def runner (g : Primitives) : Arithmetic Run Host Host Limbs where
  const n := (arithmetic.const n).eval env0
  constLimbs := limbsOf
  pack := packed
  add x y := return (← g.add.execute #[x, y])[0]
  sub x y := return (← g.sub.execute #[x, y])[0]
  mul x y := g.mul.execute (x ++ y).toArray
  div x y := g.div.execute #[x, y]
  select b s t := g.select.execute (#[b] ++ s.toArray ++ t.toArray)

/-- The per-step cost that `Cost.stepCost` certifies. -/
private def stepCost : Count := ⟨26302, 26539⟩

example (P acc : Word × Word) (b : Wire) :
    Cost.HasCost (Schedule.step arithmetic P acc b) stepCost :=
  Cost.stepCost P acc b

private def p1 : Point :=
  ⟨17777552123799933955779906779655732241715742912184938656739573121738514868268,
   2626589144620713026669568689430873010625803728049924121243784502389097019475⟩

/-- Every point is the base once and the accumulator once; `(0, q - 1)` has order two. -/
private def stepCases : List ((String × Point) × (String × Point)) :=
  let pts := [("p1", p1), ("base8", base8), ("(0,1)", Specs.BabyJubJub.zero), ("(0,q-1)", ⟨0, -1⟩)]
  pts.zip (pts.drop 1 ++ pts.take 1)

private def limbPoint (g : Primitives) (P : Point) : Run (Limbs × Limbs) :=
  return (← g.unpack.execute #[(P.x.val : Host)], ← g.unpack.execute #[(P.y.val : Host)])

/-- Hundredths of `n / d`, rounded. -/
private def hundredths (n d : Nat) : String :=
  let c := (100 * n + d / 2) / d
  s!"{c / 100}.{if c % 100 < 10 then "0" else ""}{c % 100}"

private def duration (ns : Nat) : String :=
  if ns < 10 ^ 9 then s!"{hundredths ns (10 ^ 6)} ms"
  else if ns < 3600 * 10 ^ 9 then s!"{hundredths ns (10 ^ 9)} s"
  else s!"{hundredths ns (3600 * 10 ^ 9)} h"

/-- Print and flush, so that progress shows when stdout is a file. -/
private def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

private def checkDiv (g : Primitives) (num den : Nat) : Run Unit := do
  let start ← IO.monoNanosNow
  let out ← (runner g).div (num : Host) (den : Host)
  let stop ← IO.monoNanosNow
  unless out == limbsOf ((num : Fq) * (den : Fq)⁻¹).val do
    throw <| IO.userError s!"div {num} {den}: wrong quotient"
  say s!"div {num} / {den} = {(packed out).val}, as in ZMod q, in {duration (stop - start)}"

/-- One schedule step from unpacked points, against `Specs.BabyJubJub.step` with `k = b`. -/
private def checkStep (g : Primitives) (P acc : String × Point) (b : Nat) : Run Nat := do
  let baseLimbs ← limbPoint g P.2
  let accLimbs ← limbPoint g acc.2
  modify fun t => { t with count := Count.zero }
  let t0 ← IO.monoNanosNow
  let R ← Schedule.step (runner g) baseLimbs accLimbs (b : Host)
  let t1 ← IO.monoNanosNow
  let expected := Specs.BabyJubJub.step b P.2 acc.2 0
  unless R.1 == limbsOf expected.x.val && R.2 == limbsOf expected.y.val do
    throw <| IO.userError s!"step P={P.1} acc={acc.1} b={b} differs from the spec"
  let cost := (← get).count
  unless cost == stepCost do
    throw <| IO.userError s!"step costs {cost.allocations}/{cost.constraints}"
  say s!"step P={P.1} acc={acc.1} b={b}: ({(packed R.1).val}, {(packed R.2).val}) as in the \
    spec, {cost.allocations}/{cost.constraints}, {duration (t1 - t0)}"
  return t1 - t0

def run : IO Unit := do
  let t0 ← IO.monoNanosNow
  let g := compileAll ()
  for (name, count, natives) in g.rows do
    say s!"{name}: {count.allocations} allocations, {count.constraints} constraints"
    unless natives == 0 do
      throw <| IO.userError s!"{name}: {natives} closure witnesses"
  let t1 ← IO.monoNanosNow
  say s!"compiled in {duration (t1 - t0)}"
  let total : Count :=
    ⟨254 * stepCost.allocations + g.bits.count.allocations + 2 * g.unpack.count.allocations,
     254 * stepCost.constraints + g.bits.count.constraints + 2 * g.unpack.count.constraints⟩
  unless total == (⟨allocations, constraints⟩ : Count) do throw <| IO.userError "total cost"
  let k := 2 ^ 253 + 0xb5
  let (perStep, tally) ← (do
    let bits ← g.bits.execute #[(k : Host)]
    unless bits.toList == (List.range 254).map fun i => ((k.testBit i).toNat : Host) do
      throw <| IO.userError "toBits"
    checkDiv g 1234567 0
    let (num, gen) := randNat (mkStdGen 2026) 1 (q - 1)
    let (den, _) := randNat gen 1 (q - 1)
    checkDiv g num den
    let mut steps := 0
    let mut nanos := 0
    for (P, acc) in stepCases do
      for b in [0, 1] do
        nanos := nanos + (← checkStep g P acc b)
        steps := steps + 1
    return nanos / steps) |>.run {}
  say s!"Every step matches the spec and every R1CS row holds. One step costs \
    {stepCost.allocations}/{stepCost.constraints}; with 254 steps, toBits and two unpacks the \
    circuit costs {total.allocations}/{total.constraints}, as the instance states."
  for (name, calls, nanos) in tally.time.toList.mergeSort (·.1 ≤ ·.1) do
    say s!"{name}: {calls} calls, {duration (nanos / calls)} each"
  say s!"Mean step {duration perStep}; a full 254-step run would take about \
    {duration (254 * perStep)}."

end Solution.BabyJubJubScalarMulBLS12381.Measure

def main : IO Unit := Solution.BabyJubJubScalarMulBLS12381.Measure.run
