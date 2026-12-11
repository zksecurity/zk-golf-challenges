import Solution.BabyJubJubScalarMulFixedBaseGF2.Ladder

/-! A field element is carried by its canonical word, and every word operation maps
canonical words to the canonical word of the field result. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Binary

private abbrev q := modulus

/-- The canonical word of a field element. -/
def enc (x : Fq) : Word Bool := literal boolGates x.val

theorem value_enc (x : Fq) : value (enc x) = x.val := by
  rw [enc, value_literal]
  exact Nat.mod_eq_of_lt ((ZMod.val_lt x).trans (by decide))

theorem eq_enc {w : Word Bool} {x : Fq} (h : value w = x.val) : w = enc x :=
  value_inj (h.trans (value_enc x).symm)

private theorem enc_lt (x : Fq) : value (enc x) < q := by
  rw [value_enc]
  exact ZMod.val_lt x

theorem literal_enc (k : Nat) : literal boolGates (k % q) = enc (k : Fq) := by
  rw [enc, ZMod.val_natCast]
  rfl

theorem modAdd_enc (x y : Fq) : (modAdd boolGates (enc x) (enc y)).run = enc (x + y) := by
  apply eq_enc
  rw [modAdd_correct _ _ (enc_lt x) (enc_lt y), value_enc, value_enc, ZMod.val_add]
  rfl

theorem modSub_enc (x y : Fq) : (modSub boolGates (enc x) (enc y)).run = enc (x - y) := by
  apply eq_enc
  rw [modSub_correct _ _ (enc_lt x) (enc_lt y), value_enc, value_enc]
  have hy : y.val < q := ZMod.val_lt y
  have hcast : (((x.val + q - y.val : ℕ)) : Fq) = x - y := by
    rw [Nat.cast_sub (by omega : y.val ≤ x.val + q), Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    change x + ((Specs.BabyJubJub.q : ℕ) : Fq) - y = x - y
    rw [ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast]
  rfl

theorem mulSchool_enc (x y : Fq) : (mulSchool boolGates (enc x) (enc y)).run = enc (x * y) := by
  apply eq_enc
  rw [mulSchool_correct, value_enc, value_enc, ZMod.val_mul]
  rfl

theorem windowMulConst_enc (k : Nat) (x : Fq) :
    (windowMulConst boolGates k (enc x)).run = enc ((k : Fq) * x) := by
  apply eq_enc
  rw [windowMulConst_correct, value_enc, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rfl

theorem double_enc (x : Fq) : (double boolGates (enc x)).run = enc (2 * x) := by
  apply eq_enc
  rw [double_correct _ (enc_lt x), value_enc, two_mul, two_mul, ZMod.val_add]
  rfl

theorem select_enc (c : Bool) (x y : Fq) :
    (select boolGates c (enc x) (enc y)).run = enc (if c then x else y) := by
  rw [select_bool]
  cases c <;> rfl

end Solution.BabyJubJubScalarMulFixedBaseGF2.Binary
