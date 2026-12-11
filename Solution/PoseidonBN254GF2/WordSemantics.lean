import Solution.PoseidonBN254GF2.Poseidon
import Challenge.Utils.F2Bits

namespace Solution.PoseidonBN254GF2.Binary

private abbrev Fr := Specs.Poseidon.F
private abbrev q := ZkGolfPoseidon.modulus
local instance : NeZero q := ⟨by decide⟩

/-- A word represents the canonical integer representative of a BN254 scalar. -/
def encodes (w : Word Bool) (x : Fr) := value w = x.val

private abbrev B := wordOps boolGates

private theorem encodes_lt {w : Word Bool} {x : Fr} (h : encodes w x) : value w < q :=
  h ▸ ZMod.val_lt x

private theorem lit (k : Nat) : encodes (B.literal k) (fieldOps.literal k) := by
  change value (literal boolGates (k%q)) = (k : Fr).val
  rw [value_literal, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact (Nat.mod_lt k (by decide : 0 < q)).trans (by decide)

attribute [local irreducible] modAdd modMul windowMulConst
private theorem add {w v : Word Bool} {x y : Fr} (h : encodes w x) (h' : encodes v y) :
    encodes (B.add w v).run (fieldOps.add x y).run := by
  change value ((modAdd boolGates w v).run) = (x + y).val
  rw [modAdd_correct w v (encodes_lt h) (encodes_lt h'), ZMod.val_add, h, h']

private theorem mul {w v : Word Bool} {x y : Fr} (h : encodes w x) (h' : encodes v y) :
    encodes (B.mul w v).run (fieldOps.mul x y).run := by
  change value ((modMul boolGates w v).run) = (x * y).val
  rw [modMul_correct w v (encodes_lt h), ZMod.val_mul, h, h']

private theorem mulConst (k : Nat) {w : Word Bool} {x : Fr} (h : encodes w x) :
    encodes (B.mulConst k w).run (fieldOps.mulConst k x).run := by
  change value ((windowMulConst boolGates k w).run) = ((k : Fr) * x).val
  rw [windowMulConst_correct k w, h, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]


private abbrev Encodes3 (w : Vector (Word Bool) 3) (x : Vector Fr 3) :=
  ∀ i : Fin 3, encodes w[i] x[i]

private theorem map3At {α : Type} (f : Fin 3 → Id α) (i : Fin 3) :
    (map3 f).run[i] = (f i).run := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

private theorem mapRule (f : Fin 3 → Id (Word Bool)) (g : Fin 3 → Id Fr)
    (h : ∀ i, encodes (f i).run (g i).run) :
    Encodes3 (map3 f).run (map3 g).run := fun i => by
  rw [map3At, map3At]
  exact h i

private theorem powRule {w : Word Bool} {x : Fr} (h : encodes w x) :
    encodes (pow5 B w).run (pow5 fieldOps x).run :=
  mul (mul (mul h h) (mul h h)) h

private theorem mixRule {w : Vector (Word Bool) 3} {x : Vector Fr 3}
    (h : Encodes3 w x) (i : Fin 3) :
    encodes (mixLane B i w).run (mixLane fieldOps i x).run :=
  add (add (mulConst _ (h 0)) (mulConst _ (h 1))) (mulConst _ (h 2))

private theorem arkRule {w : Vector (Word Bool) 3} {x : Vector Fr 3}
    (h : Encodes3 w x) (offset : Nat) :
    Encodes3 (ark B offset w).run (ark fieldOps offset x).run :=
  mapRule _ _ (fun i => add (h i) (lit _))

attribute [local irreducible] map3 mixLane pow5 ark

private theorem fullRule {w : Vector (Word Bool) 3} {x : Vector Fr 3}
    (h : Encodes3 w x) (offset : Nat) :
    Encodes3 (fullRound B offset w).run (fullRound fieldOps offset x).run :=
  mapRule _ _ (mixRule (arkRule (mapRule _ _ (fun i => powRule (h i))) offset))

private theorem partialRule {w : Vector (Word Bool) 3} {x : Vector Fr 3}
    (h : Encodes3 w x) (offset : Nat) :
    Encodes3 (partialRound B offset w).run (partialRound fieldOps offset x).run := by
  let wl := (B.add ((pow5 B w[0]).run) (B.literal (Specs.Poseidon.C_t3.toArray[offset]?.getD 0))).run
  let xl := (fieldOps.add ((pow5 fieldOps x[0]).run)
    (fieldOps.literal (Specs.Poseidon.C_t3.toArray[offset]?.getD 0))).run
  have he : encodes wl xl := add (powRule (h 0)) (lit _)
  have shifted : Encodes3 (w.set 0 wl) (x.set 0 xl) := by
    intro i
    rcases i with ⟨i,hi⟩
    by_cases hz : i = 0
    · subst i; simpa using he
    · simpa [Vector.getElem_set, Ne.symm hz] using h ⟨i,hi⟩
  exact mapRule _ _ (mixRule shifted)

private theorem roundsRule (f : Nat → Vector (Word Bool) 3 → Id (Vector (Word Bool) 3))
    (g : Nat → Vector Fr 3 → Id (Vector Fr 3))
    (step : ∀ i w x, Encodes3 w x → Encodes3 (f i w).run (g i x).run)
    (stride n offset : Nat) (w : Vector (Word Bool) 3) (x : Vector Fr 3) (h : Encodes3 w x) :
    Encodes3 (rounds f stride n offset w).run (rounds g stride n offset x).run := by
  induction n generalizing offset w x with
  | zero => exact h
  | succ n ih => exact ih _ _ _ (step offset w x h)

attribute [local irreducible] rounds fullRound partialRound

private theorem hashEncodes (x y : Word Bool) (a b : Fr)
    (hx : encodes x a) (hy : encodes y b) :
    encodes (hash boolGates x y).run (hashWith fieldOps a b).run := by
  have h0 : Encodes3 #v[B.literal 0, x, y] #v[fieldOps.literal 0, a, b] := by
    intro i
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact lit 0
    · exact hx
    · exact hy
  have h1 := arkRule h0 0
  have h2 := roundsRule _ _ (fun i _ _ h => fullRule h i) 3 4 3 _ _ h1
  have h3 := roundsRule _ _ (fun i _ _ h => partialRule h i) 1 57 15 _ _ h2
  have h4 := roundsRule _ _ (fun i _ _ h => fullRule h i) 3 3 72 _ _ h3
  exact mixRule (mapRule _ _ (fun i => powRule (h4 i))) 0

/-- All canonical 254-bit inputs get the exact BN254 digest from the Boolean network. -/
theorem hash_bool_correct (x y : Word Bool) (hx : value x < q) (hy : value y < q) :
    value ((hash boolGates x y).run) = ZkGolfPoseidon.hash (value x) (value y) := by
  have h := hashEncodes x y (value x : Fr) (value y : Fr)
    (ZMod.val_natCast_of_lt hx).symm (ZMod.val_natCast_of_lt hy).symm
  unfold encodes at h
  rwa [hashWith_field_eq] at h

end Solution.PoseidonBN254GF2.Binary
