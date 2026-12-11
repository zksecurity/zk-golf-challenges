import Challenge.Instances.PoseidonBN254BLS12381.Interface
import Solution.PoseidonBN254BLS12381.MulMod
import Challenge.Utils.CostR1CS

namespace Solution.PoseidonBN254BLS12381.Baseline

open Specs.BLS12381Fr
open Challenge.Instances.PoseidonBN254BLS12381.Interface
open Solution.PoseidonBN254BLS12381 (BigInt BigIntParams)
open Specs.Poseidon (C_t3 M_t3)

abbrev Host := F scalarPrime
abbrev Wire := Expression Host
abbrev Word := Vector Wire 4

instance : Fact (scalarPrime > 2) := ⟨by decide⟩

def params : BigIntParams scalarPrime 4 where
  B := 64
  W := 69
  hB := by decide
  hW := by decide
  hB1 := by decide
  hWB := by decide
  hWp := by decide
  hp := by decide

def constWire (n : Nat) : Wire := .const (n : Host)

def constWord (n : Nat) : Word :=
  Vector.ofFn fun k => constWire (n / 2 ^ (64 * k.val) % 2 ^ 64)

def pack (x : Word) : Wire :=
  Fin.foldl 4 (fun sum k => sum + constWire (2 ^ (64 * k.val)) * x[k]) 0

/-- Split a canonical value into four 64-bit limbs. The high two bits are zero. -/
def unpack (x : Wire) : Circuit Host Word := do
  let bits ← Gadgets.toBits 254 (by decide) x
  return Vector.ofFn fun k =>
    Fin.foldl 64 (fun sum j =>
      sum + constWire (2 ^ j.val) * (bits[64 * k.val + j.val]?).getD 0) 0

/-- Check the nonnegative distance to the reduction threshold. An incorrect
carry wraps this distance past 2^254 in the host field. -/
def add (x y : Wire) : Circuit Host Wire := do
  let sum := x + y
  let q := constWire ZkGolfPoseidon.modulus
  let carry ← Circuit.witnessField (.ite (.flt (.expr sum) (.expr q)) (.const 0) (.const 1))
  carry * (carry - 1) === 0
  let low := constWire (ZkGolfPoseidon.modulus-1) - sum
  let high := sum - q
  let distance ← Circuit.witnessField (.expr (low + carry * (high-low)))
  carry * (high-low) === distance-low
  let _ ← Gadgets.toBits 254 (by decide) distance
  return sum - carry * q

/-- Generic integer multiplication witnesses the Euclidean quotient and remainder
and checks the schoolbook product identity with range-constrained carries. -/
def mulWords (x y : Word) : Circuit Host Wire := do
  let r ← Solution.PoseidonBN254BLS12381.MulMod.circuit params
    ⟨x, y, constWord ZkGolfPoseidon.modulus⟩
  return pack r

/-- The straight-line schedule is shared by the circuit and its measurement runner.
Each backend implements exactly these three circuit operations. -/
structure Arithmetic (m : Type → Type) (W L : Type) where
  const : Nat → W
  constLimbs : Nat → L
  unpack : W → m L
  add : W → W → m W
  mulWords : L → L → m W

namespace Schedule
variable {m : Type → Type} [Monad m] {W L : Type} (g : Arithmetic m W L)

def fifth (x : W) : m W := do
  let a ← g.unpack x
  let x2 ← g.mulWords a a
  let b ← g.unpack x2
  let x4 ← g.mulWords b b
  let c ← g.unpack x4
  g.mulWords c a

abbrev State (W : Type) := Vector W 3

def mixColumn (state : Vector L 3) (lane : Fin 3) : m W := do
  let a ← g.mulWords state[0] (g.constLimbs M_t3[0][lane])
  let b ← g.mulWords state[1] (g.constLimbs M_t3[1][lane])
  let c ← g.mulWords state[2] (g.constLimbs M_t3[2][lane])
  let ab ← g.add a b
  g.add ab c

def mix (state : State W) : m (State W) := do
  let a ← g.unpack state[0]
  let b ← g.unpack state[1]
  let c ← g.unpack state[2]
  let words := #v[a,b,c]
  let x ← mixColumn g words 0
  let y ← mixColumn g words 1
  let z ← mixColumn g words 2
  return #v[x,y,z]

def ark (offset : Nat) (state : State W) : m (State W) := do
  let x ← g.add state[0] (g.const ((C_t3[offset]?).getD 0))
  let y ← g.add state[1] (g.const ((C_t3[offset+1]?).getD 0))
  let z ← g.add state[2] (g.const ((C_t3[offset+2]?).getD 0))
  return #v[x,y,z]

def fullSbox (state : State W) : m (State W) := do
  let x ← fifth g state[0]
  let y ← fifth g state[1]
  let z ← fifth g state[2]
  return #v[x,y,z]

def fullRound (offset : Nat) (state : State W) : m (State W) := do
  mix g (← ark g offset (← fullSbox g state))

def partialRound (offset : Nat) (state : State W) : m (State W) := do
  let x ← g.add (← fifth g state[0]) (g.const ((C_t3[offset]?).getD 0))
  mix g #v[x,state[1],state[2]]

def run (x y : W) : m W := do
  let state ← ark g 0 #v[g.const 0,x,y]
  let state ← (List.range 4).foldlM (init := state) fun s i => fullRound g (3 + 3*i) s
  let state ← (List.range 57).foldlM (init := state) fun s i => partialRound g (15 + i) s
  let state ← (List.range 3).foldlM (init := state) fun s i => fullRound g (72 + 3*i) s
  let state ← fullSbox g state
  let a ← g.unpack state[0]
  let b ← g.unpack state[1]
  let c ← g.unpack state[2]
  mixColumn g #v[a,b,c] 0


end Schedule

def arithmetic : Arithmetic (Circuit Host) Wire Word :=
  ⟨fun n => constWire (n % ZkGolfPoseidon.modulus),
   fun n => constWord (n % ZkGolfPoseidon.modulus), unpack, add, mulWords⟩

def main (input : Var Input Host) : Circuit Host (Var Output Host) :=
  Schedule.run arithmetic input.1 input.2

end Solution.PoseidonBN254BLS12381.Baseline
