import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Host
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenLimbs
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontIR

/-! The quotient a division witnesses, `num · den⁻¹` in `ZMod q`, computed with CompPoly's
eight-limb Montgomery multiplication (`MontIR`) in 57,928 IR steps. The program is sealed:
every proof reads it through `eval_quotientIR`, never by evaluating it. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

open Witgen WitgenNat WitgenBigNat IRLimbs

/-- Both operands are read as 256-bit values and bound once, as every Montgomery product
reads each limb several times. -/
def quotientProgram (num den : Wire) : M Host (VExpr Host 4) := do
  let d ← MontIR.bindL8 (MontIR.L8.ofList (readBitsAt den 0 256))
  let n ← MontIR.bindL8 (MontIR.L8.ofList (readBitsAt num 0 256))
  let o ← MontIR.quotientP n d
  Pure.pure (limbsOut o.toList 64 4)

/-- The quotient of two values in `ZMod q`, zero at a zero denominator. -/
def quotientNat (nv dv : ℕ) : ℕ := ((nv : Specs.BabyJubJub.Fq) * (dv : Specs.BabyJubJub.Fq)⁻¹).val

/-- The limbs the quotient site writes. -/
def quotientValue (num den : Wire) (env : ProverEnvironment Host) : Vector Host 4 :=
  Vector.ofFn fun j : Fin 4 =>
    ((quotientNat ((num.eval env.toEnvironment).val % 2 ^ 256)
        ((den.eval env.toEnvironment).val % 2 ^ 256) / 2 ^ (64 * j.val) % 2 ^ 64 : ℕ) : Host)

private theorem limbs_read (e : Wire) (env : ProverEnvironment Host) :
    (MontIR.limbsOfDigits (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0)
        (numChunks (0 + 256)))).Bounded ∧
      (MontIR.limbsOfDigits (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0)
        (numChunks (0 + 256)))).toNat = (e.eval env.toEnvironment).val % 2 ^ 256 := by
  have hw : (2 : ℕ) ^ 256 ≤ base ^ numChunks (0 + 256) := by
    rw [base_pow]; exact Nat.pow_le_pow_right (by norm_num) (by decide)
  obtain ⟨hb, hv⟩ := MontIR.limbsOfDigits_spec
    (bounded_ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256)))
    ((length_ofNat _ _).trans (by decide))
  refine ⟨hb, hv.trans ?_⟩
  rw [pow_zero, Nat.mul_one]
  exact lval_ofNat_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hw)

theorem computesV_quotientProgram (num den : Wire) :
    ComputesV #[] (quotientProgram num den) (quotientValue num den) := by
  have hlen (e : Wire) : (readBitsAt e 0 256).length = 8 :=
    (length_ofFnDigits _ _).trans (by decide)
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_readBitsAt_F den 0 256) (hlen den))) ?_
  intro S1 d _ hd
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_readBitsAt_F num 0 256) (hlen num))) ?_
  intro S2 n hS2 hn
  refine Computes.bind (MontIR.computesL8_quotientP hn (hd.mono hS2)) ?_
  intro S3 o _ ho
  have hq (env : ProverEnvironment Host) :=
    MontFermat.quotientLimbs_spec _ _ (limbs_read num env).1 (limbs_read den env).1
  refine Computes.pure ((evalsV_limbsOut (MontIR.evalsBig_toList ho fun env => (hq env).1)
    64 4).congr fun env => ?_)
  rw [MontIR.lval_digitsOfLimbs, (hq env).2, (limbs_read num env).2, (limbs_read den env).2]
  rfl

/-- A program's IR written with the `.ir` constructor. `toIR` matches on the program's
result, so on a concrete program it would run the program under `whnf`; the lemmas below
are proved for a variable program and only ever instantiated. -/
def sealIR {n : ℕ} (prog : M Host (VExpr Host n)) : Witgen.WitgenIR Host n :=
  .ir (prog #[]).2.toList (prog #[]).1

theorem sealIR_eq {n : ℕ} (prog : M Host (VExpr Host n)) : sealIR prog = prog.toIR :=
  (IRLimbs.toIR_eq prog).symm

theorem isIR_sealIR {n : ℕ} (prog : M Host (VExpr Host n)) :
    Challenge.WitgenIR.IsIR (sealIR prog) := trivial

def quotientIR (num den : Wire) : Witgen.WitgenIR Host 4 := sealIR (quotientProgram num den)

theorem quotientIR_eq (num den : Wire) :
    quotientIR num den = (quotientProgram num den).toIR := sealIR_eq _

theorem isIR_quotientIR (num den : Wire) : Challenge.WitgenIR.IsIR (quotientIR num den) :=
  isIR_sealIR _

theorem eval_quotientIR (num den : Wire) (env : ProverEnvironment Host) :
    (quotientIR num den).eval env = quotientValue num den env :=
  IRLimbs.eval_ir_of_eq_toIR (quotientIR_eq num den) (computesV_quotientProgram num den) env

theorem eval_quotientIR_congr (num den : Wire) {env env' : ProverEnvironment Host}
    (hn : num.eval env.toEnvironment = num.eval env'.toEnvironment)
    (hd : den.eval env.toEnvironment = den.eval env'.toEnvironment) :
    (quotientIR num den).eval env = (quotientIR num den).eval env' := by
  rw [eval_quotientIR, eval_quotientIR]
  simp only [quotientValue, hn, hd]

attribute [irreducible] quotientProgram quotientIR

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
