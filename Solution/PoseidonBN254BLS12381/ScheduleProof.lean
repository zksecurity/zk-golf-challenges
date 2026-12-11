import Solution.PoseidonBN254BLS12381.Baseline

namespace Solution.PoseidonBN254BLS12381.Baseline.Schedule

open Specs.Poseidon (C_t3 M_t3)
private abbrev Fr := Specs.Poseidon.F

/-- Interpret both packed values and their limb representation as BN254 scalars. -/
def fieldArithmetic : Arithmetic Id Fr Fr where
  const := Nat.cast
  constLimbs := Nat.cast
  unpack := id
  add := (· + ·)
  mulWords := (· * ·)

private theorem fifth_eq (a : Fr) : (fifth fieldArithmetic a).run = Specs.Poseidon.sigma a := by
  change a*a*(a*a)*a = a^5
  ring

attribute [local irreducible] M_t3 C_t3

private theorem column_eq (s : Vector Fr 3) (i : Fin 3) :
    (mixColumn fieldArithmetic s i).run = (Specs.Poseidon.mix M_t3 s)[i.val] := by
  change _ = (Vector.ofFn _)[i.val]
  rw [Vector.getElem_ofFn]
  change s[0] * (M_t3[0][i] : Fr) + s[1] * (M_t3[1][i] : Fr) + s[2] * (M_t3[2][i] : Fr) =
    (0 : Fr) + (M_t3[0][i] : Fr) * s[0] + (M_t3[1][i] : Fr) * s[1] + (M_t3[2][i] : Fr) * s[2]
  rw [zero_add, mul_comm s[0], mul_comm s[1], mul_comm s[2]]

private theorem three (s : Vector Fr 3) : #v[s[0],s[1],s[2]] = s := by
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

attribute [local irreducible] fifth mixColumn

private theorem mix_eq (s : Vector Fr 3) : (mix fieldArithmetic s).run = Specs.Poseidon.mix M_t3 s := by
  change #v[(mixColumn fieldArithmetic #v[s[0],s[1],s[2]] 0).run,
    (mixColumn fieldArithmetic #v[s[0],s[1],s[2]] 1).run,
    (mixColumn fieldArithmetic #v[s[0],s[1],s[2]] 2).run] = _
  rw [three s, column_eq, column_eq, column_eq]
  exact three _

private theorem ark_eq (off : Nat) (s : Vector Fr 3) :
    (ark fieldArithmetic off s).run = Specs.Poseidon.ark C_t3 off s := by
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have point (j : Fin 3) : s[j] + ((C_t3[off+j]?).getD 0 : Nat) =
      (Specs.Poseidon.ark C_t3 off s)[j.val] := by
    simp only [Specs.Poseidon.ark, Vector.getElem_ofFn]
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp [h]
  rcases this with rfl | rfl | rfl
  · exact point 0
  · exact point 1
  · exact point 2

private theorem box_eq (s : Vector Fr 3) :
    (fullSbox fieldArithmetic s).run = Specs.Poseidon.sboxFull s := by
  change #v[(fifth fieldArithmetic s[0]).run,(fifth fieldArithmetic s[1]).run,
    (fifth fieldArithmetic s[2]).run] = _
  simp only [fifth_eq]
  apply Eq.trans _ (three (Specs.Poseidon.sboxFull s))
  simp [Specs.Poseidon.sboxFull]

attribute [local irreducible] mix ark fullSbox

private theorem full_eq (off : Nat) (s : Vector Fr 3) :
    (fullRound fieldArithmetic off s).run = Specs.Poseidon.fullRoundCircom C_t3 M_t3 off s := by
  change (mix fieldArithmetic ((ark fieldArithmetic off ((fullSbox fieldArithmetic s).run)).run)).run = _
  rw [mix_eq, ark_eq, box_eq]
  rfl

private theorem partial_eq (off : Nat) (s : Vector Fr 3) :
    (partialRound fieldArithmetic off s).run = Specs.Poseidon.partialRoundCircom C_t3 M_t3 off s (by decide) := by
  change (mix fieldArithmetic #v[(fifth fieldArithmetic s[0]).run + ((C_t3[off]?).getD 0 : Nat),
    s[1],s[2]]).run = _
  rw [mix_eq, fifth_eq]
  unfold Specs.Poseidon.partialRoundCircom
  apply congrArg (Specs.Poseidon.mix M_t3)
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simp only [Vector.getElem_ofFn, ↓reduceIte]
    by_cases h : off < 81 <;> simp [h]
  · rfl
  · rfl

attribute [local irreducible] fullRound partialRound

private def fulls (n off : Nat) (s : Vector Fr 3) : Vector Fr 3 :=
  ((List.range n).foldlM (m := Id) (init := s) fun a i => fullRound fieldArithmetic (off+3*i) a).run

private def partials (n off : Nat) (s : Vector Fr 3) : Vector Fr 3 :=
  ((List.range n).foldlM (m := Id) (init := s) fun a i => partialRound fieldArithmetic (off+i) a).run

private theorem fulls_eq (n off : Nat) (s : Vector Fr 3) :
    fulls n off s = Specs.Poseidon.fullRoundsCircom C_t3 M_t3 n off s := by
  induction n generalizing off s with
  | zero => rfl
  | succ n ih =>
    unfold fulls
    rw [List.range_succ_eq_map]
    simp only [List.foldlM_cons, List.foldlM_map, Nat.mul_zero, Nat.add_zero]
    have hoff (y : Nat) : off + (3*y+3) = (off+3)+3*y := by omega
    simp only [Nat.mul_succ, hoff]
    apply Eq.trans (ih (off+3) ((fullRound fieldArithmetic off s).run))
    rw [full_eq]
    rfl

private theorem partials_eq (n off : Nat) (s : Vector Fr 3) :
    partials n off s = Specs.Poseidon.partialRoundsCircom C_t3 M_t3 n off s (by decide) := by
  induction n generalizing off s with
  | zero => rfl
  | succ n ih =>
    unfold partials
    rw [List.range_succ_eq_map]
    simp only [List.foldlM_cons, List.foldlM_map, Nat.add_zero]
    have hoff (y : Nat) : off+y.succ = (off+1)+y := by omega
    have f : (fun x y => partialRound fieldArithmetic (off+y.succ) x) =
        (fun x y => partialRound fieldArithmetic (off+1+y) x) := by
      funext x y; rw [hoff y]
    rw [f]
    apply Eq.trans (ih (off+1) ((partialRound fieldArithmetic off s).run))
    rw [partial_eq]
    rfl

theorem run_field_eq (x y : Fr) :
    (run fieldArithmetic x y).run = Specs.Poseidon.poseidon2 #v[x,y] := by
  let a := (ark fieldArithmetic 0 #v[(0 : Fr),x,y]).run
  let b := fulls 4 3 a
  let c := partials 57 15 b
  let d := fulls 3 72 c
  let e := (fullSbox fieldArithmetic d).run
  change (mixColumn fieldArithmetic #v[e[0],e[1],e[2]] 0).run = _
  rw [three, column_eq]
  simp only [e, d, c, b, a, box_eq, fulls_eq, partials_eq, ark_eq]
  rfl

end Solution.PoseidonBN254BLS12381.Baseline.Schedule
