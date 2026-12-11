import Solution.PoseidonBN254GF2.Window

namespace Solution.PoseidonBN254GF2.Binary

open Specs.Poseidon (C_t3 M_t3)

structure ScalarOps (m : Type → Type) (S : Type) where
  literal : Nat → S
  add : S → S → m S
  mul : S → S → m S
  mulConst : Nat → S → m S

variable {m : Type → Type} {S W : Type} [Monad m] (ops : ScalarOps m S)

def pow5 (a : S) : m S := do
  let square ← ops.mul a a
  let fourth ← ops.mul square square
  ops.mul fourth a

def mixLane (column : Fin 3) (s : Vector S 3) : m S := do
  let a ← ops.mulConst M_t3[0][column] s[0]
  let b ← ops.mulConst M_t3[1][column] s[1]
  let c ← ops.mulConst M_t3[2][column] s[2]
  ops.add (← ops.add a b) c

def map3 (f : Fin 3 → m S) : m (Vector S 3) := do
  return #v[← f 0, ← f 1, ← f 2]

def ark (offset : Nat) (s : Vector S 3) : m (Vector S 3) :=
  map3 fun i => ops.add s[i] (ops.literal (C_t3.toArray[offset + i.val]?.getD 0))

def fullRound (offset : Nat) (s : Vector S 3) : m (Vector S 3) := do
  let boxed ← map3 fun i => pow5 ops s[i]
  let shifted ← ark ops offset boxed
  map3 fun i => mixLane ops i shifted

def partialRound (offset : Nat) (s : Vector S 3) : m (Vector S 3) := do
  let boxed ← pow5 ops s[0]
  let lane ← ops.add boxed (ops.literal (C_t3.toArray[offset]?.getD 0))
  let shifted := s.set 0 lane
  map3 fun i => mixLane ops i shifted

def rounds (step : Nat → Vector S 3 → m (Vector S 3)) (stride : Nat) :
    Nat → Nat → Vector S 3 → m (Vector S 3)
  | 0, _, s => pure s
  | n+1, offset, s => do
    rounds step stride n (offset + stride) (← step offset s)

/-- The pinned circomlib schedule. Only lane zero of the final mix is used. -/
def hashWith (x y : S) : m S := do
  let s ← ark ops 0 #v[ops.literal 0, x, y]
  let s ← rounds (fullRound ops) 3 4 3 s
  let s ← rounds (partialRound ops) 1 57 15 s
  let s ← rounds (fullRound ops) 3 3 72 s
  mixLane ops 0 (← map3 fun i => pow5 ops s[i])

def wordOps (g : Gates m W) : ScalarOps m (Word W) where
  literal := fun k => literal g (k % ZkGolfPoseidon.modulus)
  add := modAdd g
  mul := modMul g
  mulConst := windowMulConst g

def hash (g : Gates m W) (x y : Word W) : m (Word W) :=
  hashWith (wordOps g) x y

section Correctness

private abbrev Fr := Specs.Poseidon.F

def fieldOps : ScalarOps Id Specs.Poseidon.F where
  literal := Nat.cast
  add := (· + ·)
  mul := (· * ·)
  mulConst := fun k x => (k : Fr) * x

private theorem map3_id (f : Fin 3 → Fr) :
    (map3 (m := Id) f).run = Vector.ofFn f := by
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

private theorem pow5_eq (a : Fr) : pow5 fieldOps a = Specs.Poseidon.sigma a := by
  change a*a*(a*a)*a = a^5
  ring

private theorem mapPow_eq (s : Vector Fr 3) :
    (map3 (m := Id) (fun i => pow5 fieldOps s[i])).run = Specs.Poseidon.sboxFull s := by
  apply Eq.trans (map3_id (fun i => (pow5 fieldOps s[i]).run))
  ext i hi
  simp [Specs.Poseidon.sboxFull, pow5_eq, Id.run]

private theorem mixLane_eq (j : Fin 3) (s : Vector Fr 3) :
    (mixLane fieldOps j s).run = (Specs.Poseidon.mix M_t3 s)[j.val] := by
  change _ = (Vector.ofFn _)[j.val]
  rw [Vector.getElem_ofFn]
  change _ = (0 : Fr) + (M_t3[0][j] : Fr) * s[0] + (M_t3[1][j] : Fr) * s[1] +
    (M_t3[2][j] : Fr) * s[2]
  simp only [zero_add]
  rfl

private theorem mapMix_eq (s : Vector Fr 3) :
    (map3 (m := Id) (fun i => mixLane fieldOps i s)).run = Specs.Poseidon.mix M_t3 s := by
  apply Eq.trans (map3_id (fun i => (mixLane fieldOps i s).run))
  ext i hi
  simpa using mixLane_eq ⟨i, hi⟩ s

private theorem ark_eq (offset : Nat) (s : Vector Fr 3) :
    (ark fieldOps offset s).run = Specs.Poseidon.ark C_t3 offset s := by
  unfold ark
  apply Eq.trans (map3_id (fun i => s[i] + (C_t3.toArray[offset + i]?.getD 0 : Nat)))
  ext i hi
  simp only [Specs.Poseidon.ark, Vector.getElem_ofFn]
  split
  · rename_i hk
    rw [Array.getElem?_eq_getElem]
    rfl
  · rename_i hk
    rw [Array.getElem?_eq_none]
    · simp
    · simpa using hk

attribute [local irreducible] map3 ark pow5 mixLane C_t3 M_t3
private theorem fullRound_eq (offset : Nat) (s : Vector Fr 3) :
    (fullRound fieldOps offset s).run = Specs.Poseidon.fullRoundCircom C_t3 M_t3 offset s := by
  change (map3 (m := Id) (fun i => mixLane fieldOps i
    ((ark fieldOps offset ((map3 (m := Id) (fun j => pow5 fieldOps s[j])).run)).run))).run = _
  rw [mapMix_eq, ark_eq, mapPow_eq]
  rfl

private theorem partialRound_eq (offset : Nat) (s : Vector Fr 3) :
    (partialRound fieldOps offset s).run =
      Specs.Poseidon.partialRoundCircom C_t3 M_t3 offset s (by decide) := by
  let t := s.set 0 ((pow5 fieldOps s[0]).run + (C_t3.toArray[offset]?.getD 0 : Nat))
  change (map3 (m := Id) (fun i => mixLane fieldOps i t)).run = _
  rw [mapMix_eq]
  unfold Specs.Poseidon.partialRoundCircom
  apply congrArg (Specs.Poseidon.mix M_t3)
  ext i hi
  by_cases h : i = 0
  · subst i
    simp only [t, Vector.getElem_set_self, Vector.getElem_ofFn, ↓reduceIte, pow5_eq, Id.run]
    split
    · rw [Array.getElem?_eq_getElem]
      rfl
    · rename_i hk
      rw [Array.getElem?_eq_none]
      · simp
      · simpa using hk
  · simp [t, Vector.getElem_set_ne, h, Ne.symm h]

private theorem fullRounds_eq (n offset : Nat) (s : Vector Fr 3) :
    (rounds (fullRound fieldOps) 3 n offset s).run =
      Specs.Poseidon.fullRoundsCircom C_t3 M_t3 n offset s := by
  induction n generalizing offset s with
  | zero => rfl
  | succ n ih =>
    change (rounds (fullRound fieldOps) 3 n (offset + 3) ((fullRound fieldOps offset s).run)).run = _
    rw [ih, fullRound_eq]
    rfl

private theorem partialRounds_eq (n offset : Nat) (s : Vector Fr 3) :
    (rounds (partialRound fieldOps) 1 n offset s).run =
      Specs.Poseidon.partialRoundsCircom C_t3 M_t3 n offset s (by decide) := by
  induction n generalizing offset s with
  | zero => rfl
  | succ n ih =>
    change (rounds (partialRound fieldOps) 1 n (offset + 1) ((partialRound fieldOps offset s).run)).run = _
    rw [ih, partialRound_eq]
    rfl

/-- The circuit schedule, interpreted in the BN254 field, agrees with the
challenge permutation for all ordered pairs of inputs. -/
theorem hashWith_field_eq (x y : Specs.Poseidon.F) :
    (hashWith fieldOps x y).run = Specs.Poseidon.poseidon2 #v[x, y] := by
  let a := (ark fieldOps 0 #v[(0 : Fr), x, y]).run
  let b := (rounds (fullRound fieldOps) 3 4 3 a).run
  let c := (rounds (partialRound fieldOps) 1 57 15 b).run
  let d := (rounds (fullRound fieldOps) 3 3 72 c).run
  change (mixLane fieldOps 0 ((map3 (m := Id) (fun i => pow5 fieldOps d[i])).run)).run = _
  rw [mixLane_eq, mapPow_eq]
  simp only [a, b, c, d, fullRounds_eq, partialRounds_eq, ark_eq]
  rfl

end Correctness

end Solution.PoseidonBN254GF2.Binary
