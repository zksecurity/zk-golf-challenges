import Solution.BabyJubJubScalarMulGF2.Ladder

/-! Run with `lake env lean --run Measure/BabyJubJubScalarMulGF2.lean [quick]` in the
Lean project. The circuit is written once against `ScalarOps`; this replays it three ways,
independently of the cost proof:

* on natural numbers mod `q`, against `Specs.BabyJubJub.mul`;
* with each word operation charged the ANDs that its gate-level definition emits;
* bit-sliced at gate level, where each bit of a `UInt64` carries one of 64 inputs and the
  counter sees the same AND and XOR calls as the circuit builder. This takes about two hours on
  one core, so `quick` skips it. -/

open Solution.BabyJubJubScalarMulGF2.Binary

namespace BabyJubJubMeasurement

private abbrev q := Specs.BabyJubJub.q

private def natOps : ScalarOps Id Bool Nat where
  literal k := k % q
  add a b := (a + b) % q
  sub a b := (a + q - b) % q
  mul a b := a * b % q
  mulConst k a := k * a % q
  double a := 2 * a % q
  select c a b := if c then a else b

private def natVar (k x y : Nat) : Nat × Nat :=
  (scalarMulVar natOps (List.range 254).reverse invBits k.testBit x y).run

private def spec (k : Nat) (P : Specs.BabyJubJub.Point) : Nat × Nat :=
  let R := Specs.BabyJubJub.mul k P
  (R.x.val, R.y.val)

structure Counts where
  products : Nat := 0
  xors : Nat := 0
deriving Inhabited, Repr

private def countGates : Gates (StateM Counts) Unit where
  const _ := ()
  xor _ _ := modify fun s => { s with xors := s.xors + 1 }
  andGate _ _ := modify fun s => { s with products := s.products + 1 }

private def ands {α : Type} (act : StateM Counts α) : Nat := (act.run {}).2.products

private def unitWord : Word Unit := Vector.replicate 254 ()

/-- Every word operation is charged the ANDs its gate-level definition emits, so running the
generic algorithm with these operations counts the circuit's ANDs. -/
private def chargedOps : ScalarOps (StateM Nat) Unit Unit :=
  let charge (n : Nat) : StateM Nat Unit := modify (· + n)
  let addN := ands (modAdd countGates unitWord unitWord)
  let subN := ands (modSub countGates unitWord unitWord)
  let mulN := ands (mulSchool countGates unitWord unitWord)
  let constN := ands (windowMulConst countGates coeffA unitWord)
  let doubleN := ands (double countGates unitWord)
  let selectN := ands (select countGates () unitWord unitWord)
  { literal := fun _ => ()
    add := fun _ _ => charge addN
    sub := fun _ _ => charge subN
    mul := fun _ _ => charge mulN
    mulConst := fun _ _ => charge constN
    double := fun _ => charge doubleN
    select := fun _ _ _ => charge selectN }

private def bitGates : Gates (StateM Counts) UInt64 where
  const b := if b then ~~~(0 : UInt64) else 0
  xor a b := fun s => (a ^^^ b, { s with xors := s.xors + 1 })
  andGate a b := fun s => (a &&& b, { s with products := s.products + 1 })

private def pack (values : Array Nat) : Word UInt64 :=
  Vector.ofFn fun i => Id.run do
    let mut wire : UInt64 := 0
    for h : j in [:values.size] do
      if values[j].testBit i then wire := wire ||| (1 <<< j.toUInt64)
    return wire

private def unpack (word : Word UInt64) (j : Nat) : Nat := Id.run do
  let mut value := 0
  for h : i in [:254] do
    if ((word[i] >>> j.toUInt64) &&& 1) == 1 then value := value + 2^i
  return value

private def p1 : Specs.BabyJubJub.Point :=
  ⟨17777552123799933955779906779655732241715742912184938656739573121738514868268,
   2626589144620713026669568689430873010625803728049924121243784502389097019475⟩

private def p2 : Specs.BabyJubJub.Point :=
  ⟨16540640123574156134436876038791482806971768689494387082833631921987005038935,
   20819045374670962167435360035096875258406992893633759881276124905556507972311⟩

/-- Edge scalars, then pseudo-random 254-bit ones. -/
private def scalars : Array Nat := Id.run do
  let mut out := #[0, 1, 2, 3, 2^253, 2^254 - 1, Specs.BabyJubJub.order,
    Specs.BabyJubJub.order + 1, q, q - 1]
  let mut s := 0x9e3779b97f4a7c15
  while out.size < 64 do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2^256
    out := out.push (s % 2^254)
  return out

/-- On-curve bases: the circomlibjs points, `base8`, the neutral point and some multiples. -/
private def points : Array Specs.BabyJubJub.Point :=
  #[p1, p2, Specs.BabyJubJub.base8, Specs.BabyJubJub.zero, Specs.BabyJubJub.add p1 p1,
    Specs.BabyJubJub.add p1 p2, Specs.BabyJubJub.mul 5 Specs.BabyJubJub.base8]

private def cases : Array (Nat × Specs.BabyJubJub.Point) :=
  (scalars.zip (Array.range scalars.size)).map fun (k, j) =>
    (k, points[j % points.size]?.getD Specs.BabyJubJub.zero)

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"mismatch: {label}"

def run (full : Bool) : IO Unit := do
  for (k, P) in cases do
    check s!"natural k = {k}" (natVar k P.x.val P.y.val == spec k P)
  IO.println s!"{cases.size} products match on ℕ mod q"
  let ands := ((scalarMulVar chargedOps (List.range 254).reverse invBits (fun _ => ()) () ()).run
    0).2
  IO.println s!"charged ANDs {ands}"
  check "charged count" (ands == 696698188)
  unless full do return
  let ((outX, outY), counts) := (scalarMul bitGates (pack (cases.map (·.1)))
    (pack (cases.map (·.2.x.val))) (pack (cases.map (·.2.y.val)))).run {}
  for h : j in [:cases.size] do
    let (k, P) := cases[j]
    check s!"gate-level k = {k}" ((unpack outX j, unpack outY j) == spec k P)
  IO.println s!"gate level: {cases.size} products match, AND {counts.products}, XOR {counts.xors}"
  check "gate-level count" (counts.products == 696698188)

end BabyJubJubMeasurement

def main (args : List String) : IO Unit := BabyJubJubMeasurement.run (args != ["quick"])
