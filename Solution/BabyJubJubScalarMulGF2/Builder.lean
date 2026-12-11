import Solution.BabyJubJubScalarMulGF2.Compiler
import Solution.BabyJubJubScalarMulGF2.Ladder
import Challenge.Utils.F2Bits

namespace Solution.BabyJubJubScalarMulGF2.Builder

open Challenge.F2Bits

abbrev K := F p2
abbrev W := Compiler.Linear K
abbrev M := StateM (Array (Compiler.Gate K))

/-- GF(2) addition represents XOR, so only AND allocates a product wire. -/
def gates (width : Nat) : Binary.Gates M W where
  const b := .const (if b then 1 else 0)
  xor a b := pure (.add a b)
  andGate a b := do
    let s ← get
    set (s.push (a,b))
    pure (.wire (width + s.size))

/-- The scalar, `x` and `y` occupy the first 762 wires, in the order of `toElements`.
Building this list materializes the whole netlist, so it must never run. -/
@[noinline, never_extract] def layout (width : Nat) :
    (Binary.Word W × Binary.Word W) × Array (Compiler.Gate K) :=
  (Binary.scalarMul (gates width) (.ofFn fun i => .wire i.val)
    (.ofFn fun i => .wire (254 + i.val)) (.ofFn fun i => .wire (508 + i.val))).run #[]

end Solution.BabyJubJubScalarMulGF2.Builder
