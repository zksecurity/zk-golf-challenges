import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

/-! How host values represent elements of `ZMod q`: a packed wire holds the canonical
representative, a limb word its 64-bit digits, a bit wire zero or one. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)

instance : NeZero q := ⟨by decide⟩

def ScalarAt (env : Environment Host) (x : Wire) (v : Fq) : Prop :=
  (x.eval env).val = v.val

def LimbsAt (env : Environment Host) (x : Word) (v : Fq) : Prop :=
  let d := x.map (Expression.eval env)
  BigInt.Normalized 64 d ∧ BigInt.value 64 d = v.val

def BitAt (env : Environment Host) (b : Wire) (β : Bool) : Prop :=
  b.eval env = if β then 1 else 0

def digit (x k : Nat) := x / 2^(64*k) % 2^64

theorem digit_lt (x k : Nat) : digit x k < 2^64 := Nat.mod_lt _ (by decide)

theorem normalized_of_digits {x : Nat} {d : Vector Host 4}
    (h : ∀ i : Fin 4, d[i].val = digit x i.val) : BigInt.Normalized 64 d := by
  intro i
  rw [h i]
  exact digit_lt x i.val

theorem value_of_digits {x : Nat} {d : Vector Host 4}
    (h : ∀ i : Fin 4, d[i].val = digit x i.val) (hx : x < 2^256) : BigInt.value 64 d = x := by
  rw [BigInt.value_eq_sum]
  simp only [h, digit]
  simp [Fin.sum_univ_succ]
  omega

theorem scalarConst (env : Environment Host) (n : Nat) :
    ScalarAt env (arithmetic.const n) (n : Fq) := by
  change ((n % q : Nat) : Host).val = _
  rw [ZMod.val_natCast _ n,
    ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt n (by decide)) (lt_trans q_lt width_lt))]

private theorem digits_const (env : Environment Host) (n : Nat) (i : Fin 4) :
    ((constWord n).map (Expression.eval env))[i].val = digit n i.val := by
  simp only [constWord, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, constWire,
    Expression.eval]
  exact ZMod.val_natCast_of_lt (lt_trans (digit_lt n i.val) (by decide : 2^64 < scalarPrime))

theorem constWord_valid (env : Environment Host) (n : Nat) (hn : n < 2^256) :
    BigInt.Normalized 64 ((constWord n).map (Expression.eval env)) ∧
      BigInt.value 64 ((constWord n).map (Expression.eval env)) = n :=
  ⟨normalized_of_digits (digits_const env n), value_of_digits (digits_const env n) hn⟩

theorem constLimbs (env : Environment Host) (n : Nat) :
    LimbsAt env (arithmetic.constLimbs n) (n : Fq) := by
  constructor
  · exact normalized_of_digits (digits_const env _)
  · rw [ZMod.val_natCast]
    apply value_of_digits (digits_const env _)
    exact lt_trans (Nat.mod_lt _ (by decide)) (lt_trans q_lt (by decide))

private theorem evalAccum (env : Environment Host) (f : Nat → Wire) (x n : Nat)
    (h : ∀ j < n, (f j).eval env = ((x / 2^j % 2 : Nat) : Host)) :
    (Fin.foldl n (fun sum j => sum + constWire (2^j.val) * f j.val) 0).eval env =
      ((x % 2^n : Nat) : Host) := by
  induction n with
  | zero => simp [Expression.eval, Nat.mod_one]
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    change _ + ((2^n : Nat) : Host) * (f n).eval env = _
    simp only [Fin.val_castSucc]
    rw [ih (fun j hj => h j (by omega)), h n (by omega), pow_succ, Nat.mod_mul]
    push_cast
    rfl

theorem unpack_digits (env : Environment Host) (bits : Vector Wire 254)
    (x : Host) (hx : x.val < 2^254)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 x) :
    let words := Vector.ofFn fun k : Fin 4 => Fin.foldl 64
      (fun sum j => sum + constWire (2 ^ j.val) * (bits[64*k.val+j.val]?).getD 0) 0
    ∀ k : Fin 4, (words[k].eval env).val = digit x.val k.val := by
  intro words k
  simp only [words, Fin.getElem_fin, Vector.getElem_ofFn]
  have hbit (j : Nat) (_ : j < 64) :
      ((bits[64*k.val+j]?).getD 0).eval env =
        (((x.val / 2^(64*k.val)) / 2^j % 2 : Nat) : Host) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    by_cases hi : 64*k.val+j < 254
    · have h := congrArg (fun bs : Vector Host 254 => bs[64*k.val+j]) hb
      simpa [hi, Utils.Bits.getElem_fieldToBits, Nat.shiftRight_eq_div_pow] using h
    · have hlt : x.val < 2^(64*k.val+j) :=
        lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hi, Nat.div_eq_of_lt hlt, Expression.eval]
  rw [evalAccum env _ (x.val / 2 ^ (64*k.val)) 64 hbit]
  exact ZMod.val_natCast_of_lt (lt_trans (digit_lt _ _) (by decide : 2^64 < scalarPrime))

theorem unpack_rep (env : Environment Host) (bits : Vector Wire 254) (x : Host)
    (v : Fq) (hx : x.val = v.val)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 x) :
    LimbsAt env (Vector.ofFn fun k : Fin 4 => Fin.foldl 64
      (fun sum j => sum + constWire (2 ^ j.val) * (bits[64*k.val+j.val]?).getD 0) 0) v := by
  have vx : v.val < q := v.val_lt
  have digits := unpack_digits env bits x (hx ▸ lt_trans vx q_lt) hb
  constructor
  · apply normalized_of_digits (x := x.val)
    simpa only [Fin.getElem_fin, Vector.getElem_map] using digits
  · rw [← hx]
    apply value_of_digits (x := x.val)
    · simpa only [Fin.getElem_fin, Vector.getElem_map] using digits
    · have : q < 2^256 := by decide
      omega

/-- Recombining four limbs into the host field is exact for canonical values. -/
theorem pack_eq (env : Environment Host) (x : Word) :
    (pack x).eval env = ((BigInt.value 64 (x.map (Expression.eval env)) : Nat) : Host) := by
  rw [BigInt.value_eq_sum]
  simp [pack, Fin.foldl_succ_last, Fin.sum_univ_succ, Fin.getElem_fin, constWire,
    Expression.eval]
  ring

theorem pack_rep (env : Environment Host) (x : Word) (v : Fq)
    (h : LimbsAt env x v) : ScalarAt env (pack x) v := by
  unfold ScalarAt
  rw [pack_eq, h.2, ZMod.val_natCast_of_lt (lt_trans v.val_lt (lt_trans q_lt width_lt))]

/-- A canonical packed value below `2^254`, the bound `unpack` needs. -/
theorem ScalarAt.lt {env : Environment Host} {x : Wire} {v : Fq} (h : ScalarAt env x v) :
    (x.eval env).val < 2 ^ 254 :=
  h ▸ lt_trans v.val_lt q_lt

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
