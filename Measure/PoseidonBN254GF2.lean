import Solution.PoseidonBN254GF2.Poseidon

/-! Run with `lake env lean --run Measure/PoseidonBN254GF2.lean` in the Lean project.
Each bit position in a UInt64 evaluates one independent input pair. The counter
visits the same calls to XOR and AND as the circuit builder. -/

open Solution.PoseidonBN254GF2.Binary

namespace PoseidonMeasurement

structure Counts where
  products : Nat := 0
  xors : Nat := 0
deriving Inhabited, Repr

private def gates : Gates (StateM Counts) UInt64 where
  const b := if b then ~~~(0 : UInt64) else 0
  xor a b := fun s => (a ^^^ b, { s with xors := s.xors + 1 })
  andGate a b := fun s => (a &&& b, { s with products := s.products + 1 })

private def inputs : Array (Nat × Nat) :=
  let q := ZkGolfPoseidon.modulus
  #[(0, 0), (1, 2), (2, 1), (q-1, q-1), (2^253, q-1), (q-1, 0), (0, 2),
    (123456789012345678901234567890, 987654321098765432109876543210)]

private def pack (pick : Nat × Nat → Nat) : Word UInt64 :=
  Vector.ofFn fun i => Id.run do
    let mut wire : UInt64 := 0
    for h : j in [:inputs.size] do
      if (pick inputs[j]).testBit i then wire := wire ||| (1 <<< j.toUInt64)
    return wire

private def unpack (word : Word UInt64) (j : Nat) : Nat := Id.run do
  let mut value := 0
  for h : i in [:254] do
    if ((word[i] >>> j.toUInt64) &&& 1) == 1 then value := value + 2^i
  return value

def run : IO Unit := do
  let (digest, counts) := (hash gates (pack Prod.fst) (pack Prod.snd)).run {}
  for h : j in [:inputs.size] do
    let (x, y) := inputs[j]
    unless unpack digest j == ZkGolfPoseidon.hash x y do
      throw <| IO.userError s!"digest mismatch on ({x}, {y})"
  IO.println s!"{inputs.size} complete hashes match the BN254 specification"
  IO.println s!"AND {counts.products}, XOR {counts.xors}"
  IO.println s!"GF(2) allocations {counts.products}, constraints {counts.products}, score {2*counts.products}"

end PoseidonMeasurement

def main : IO Unit := PoseidonMeasurement.run
