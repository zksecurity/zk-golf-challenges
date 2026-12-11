import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline

/-! Computable witnesses: each witness reads only the inputs and earlier cells, and each
primitive's output reads only cells below its end. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Access
variable {α β : Type}

def Reads (n : Nat) (x : Wire) :=
  ProverEnvironment.OnlyAccessedBelow n fun env : ProverEnvironment Host => x.eval env.toEnvironment
def WordReads (n : Nat) (x : Word) := ∀ i : Fin 4, Reads n x[i]

def Safe (n : Nat) (c : Circuit Host α) (p : Nat → α → Prop) := ∀ k, n ≤ k →
  c.ComputableWitnesses k ∧ p (k + c.localLength k) (c.output k)

theorem readsLater {n k x} (h : Reads n x) (hk : n ≤ k) : Reads k x :=
  fun a b hab => h a b (ProverEnvironment.agreesBelow_of_le hab hk)
theorem wordLater {n k x} (h : WordReads n x) (hk : n ≤ k) : WordReads k x :=
  fun i => readsLater (h i) hk

theorem Safe.pure {n} (a : α) {p : Nat → α → Prop} (h : ∀ k, n ≤ k → p k a) :
    Safe n (pure a) p := fun k hk => ⟨fun _ _ => trivial, h k hk⟩

theorem Safe.bind {n} {c : Circuit Host α} {f : α → Circuit Host β}
    {p : Nat → α → Prop} {q : Nat → β → Prop} (hc : Safe n c p)
    (hf : ∀ k, n ≤ k → ∀ a, p k a → Safe k (f a) q) : Safe n (c >>= f) q := by
  intro k hk
  obtain ⟨h₁,ha⟩ := hc k hk
  obtain ⟨h₂,hb⟩ := hf _ (by omega) _ ha _ le_rfl
  constructor
  · intro e e'
    unfold Operations.ComputableWitnesses Operations.forAllFlat
    rw [Circuit.bind_forAll]
    exact ⟨h₁ e e', h₂ e e'⟩
  · simpa only [Circuit.bind_output_eq, Circuit.bind_localLength_eq, Nat.add_assoc] using hb

theorem Safe.weaken {n} {c : Circuit Host α} {p q : Nat → α → Prop} (hc : Safe n c p)
    (h : ∀ k a, p k a → q k a) : Safe n c q :=
  fun k hk => ⟨(hc k hk).1, h _ _ (hc k hk).2⟩

theorem constReads (n k : Nat) : Reads n (constWire k) := fun _ _ _ => rfl
theorem constLimbsRead (n k : Nat) : WordReads n (constWord k) := by
  intro i; simp only [constWord, Fin.getElem_fin, Vector.getElem_ofFn]; apply constReads

theorem plus {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a+b) :=
  fun e e' h => congrArg₂ (· + ·) (ha e e' h) (hb e e' h)
theorem times {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a*b) :=
  fun e e' h => congrArg₂ (· * ·) (ha e e' h) (hb e e' h)
theorem minus {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a-b) :=
  fun e e' h => by
    change (a-b).eval e.toEnvironment = (a-b).eval e'.toEnvironment
    rw [eval_sub, eval_sub]
    exact congrArg₂ (· - ·) (ha e e' h) (hb e e' h)

theorem foldReads {n m : Nat} (f : Wire → Fin m → Wire) (a : Wire)
    (ha : Reads n a) (h : ∀ z i, Reads n z → Reads n (f z i)) :
    Reads n (Fin.foldl m f a) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact h _ _ (ih (fun z i => f z i.castSucc) fun z i => h z i.castSucc)

theorem packReads {n} {x : Word} (hx : WordReads n x) : Reads n (pack x) :=
  foldReads _ _ (constReads _ 0) fun _ i hz => plus hz (times (constReads _ _) (hx i))

/-- A scalar witness whose generator reads only cells below the current offset. -/
theorem witnessSafe {n} (e : Witgen.FExpr Host)
    (he : ∀ k, n ≤ k → ∀ env env' : ProverEnvironment Host, env.AgreesBelow k env' →
      (Witgen.WitgenIR.ofFExpr e).eval env = (Witgen.WitgenIR.ofFExpr e).eval env') :
    Safe n (Circuit.witnessField e) Reads := by
  intro k hk
  constructor
  · intro env env'
    exact ⟨he k hk env env', trivial⟩
  · intro env env' h
    exact h k (by change k < k+1; omega)

theorem exprSafe {n} {a : Wire} (ha : Reads n a) :
    Safe n (Circuit.witnessField (.expr a)) Reads :=
  witnessSafe _ fun k hk env env' h => by
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval]
    exact congrArg (fun x : Host => #v[x]) (readsLater ha hk env env' h)

theorem equalitySafe {n} (a b : Wire) :
    Safe n (a === b) (fun _ _ => True) := fun _ _ => ⟨fun _ _ => by
  simp only [Operations.ComputableWitnesses, Operations.forAllFlat, circuit_norm, Operations.forAll]
  unfold FormalAssertion.toSubcircuit
  rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
  simp only [circuit_norm, Gadgets.Equality.main, Operations.forAllFlat], trivial⟩

theorem bitsSafe {n x} (hx : Reads n x) : Safe n (Gadgets.toBits 254 (by decide) x)
    (fun k bs => ∀ i : Fin 254, Reads k bs[i]) := by
  intro k hk
  constructor
  · have hcw := FormalCircuitBase.computableWitnesses_implies
        (toBitsComputableWitnesses (p := Specs.BLS12381Fr.scalarPrime) 254 (by decide))
        k x (by
          intro e e' he
          simpa only [circuit_norm] using (readsLater hx hk) e e' he)
    intro e e'
    change FlatOperation.forAll k _
        (((Gadgets.toBits 254 (by decide)).toSubcircuit k x).ops.toFlat) ∧ True
    constructor
    · unfold GeneralFormalCircuit.toSubcircuit GeneralFormalCircuit.WithHint.toSubcircuit
      rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
      exact hcw e e'
    · trivial
  · intro i e e' he
    have hout : (Gadgets.toBits 254 (by decide) x).output k =
        Vector.mapRange 254 (fun j => (var ⟨k+j⟩ : Wire)) := by
      simp only [circuit_norm, Gadgets.toBits]
    have hw : ((Gadgets.toBits 254 (by decide) x).output k)[i] = (var ⟨k+i.val⟩ : Wire) :=
      hout ▸ Vector.getElem_mapRange i.val i.isLt
    change (((Gadgets.toBits 254 (by decide) x).output k)[i]).eval e.toEnvironment =
      (((Gadgets.toBits 254 (by decide) x).output k)[i]).eval e'.toEnvironment
    rw [hw]
    apply he
    have hlen : (Gadgets.toBits 254 (by decide) x).localLength k = 254 := by
      simp only [circuit_norm, Gadgets.toBits]
    rw [hlen]
    change k+i.val < k+254
    omega

theorem unpackSafe {n x} (hx : Reads n x) : Safe n (unpack x) WordReads := by
  unfold unpack
  apply Safe.bind (bitsSafe hx)
  intro n' _ bits hbits
  apply Safe.pure
  intro k hk i
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  apply foldReads _ _ (constReads _ 0)
  intro z j hz
  apply plus hz
  apply times (constReads k _)
  by_cases h : 64*i.val+j.val < 254
  · simpa [h] using readsLater (hbits ⟨_,h⟩) hk
  · have hzero : Reads k (0 : Wire) := fun _ _ _ => rfl
    simpa [h] using hzero

private theorem carrySafe {n x y} (hx : Reads n x) (hy : Reads n y) :
    Safe n (Circuit.witnessField (.ite (.flt (.expr (x+y)) (.expr (constWire q)))
      (.const 0) (.const 1))) Reads :=
  witnessSafe _ fun k hk e e' he => by
    have hh := (readsLater (plus hx hy) hk) e e' he
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Witgen.BExpr.eval]
    change (x+y).eval e.toEnvironment = (x+y).eval e'.toEnvironment at hh
    exact congrArg (fun z : Host =>
      #v[if decide (FiniteField.val z < FiniteField.val ((constWire q).eval e.toEnvironment)) = true
        then (0 : Host) else 1]) hh

theorem addSafe {n x y} (hx : Reads n x) (hy : Reads n y) : Safe n (add x y) Reads := by
  unfold add
  apply Safe.bind (carrySafe hx hy)
  intro k hk c hc
  apply Safe.bind (equalitySafe _ _)
  intro k' hk' _ _
  have hs := readsLater (plus hx hy) (hk.trans hk')
  have hq := constReads k' q
  have hlo := minus (constReads k' (q-1)) hs
  have hhi := minus hs hq
  have hcarry := readsLater hc hk'
  have hr := minus hs (times hcarry hq)
  apply Safe.bind (exprSafe (plus hlo (times hcarry (minus hhi hlo))))
  intro l hl d hd
  apply Safe.bind (equalitySafe _ _)
  intro l' hl' _ _
  apply Safe.bind (bitsSafe (readsLater hd hl'))
  intro l'' hl'' _ _
  exact Safe.pure _ fun _ h => readsLater hr (((hl.trans hl').trans hl'').trans h)

private theorem borrowSafe {n x y} (hx : Reads n x) (hy : Reads n y) :
    Safe n (Circuit.witnessField (.ite (.flt (.expr x) (.expr y)) (.const 1) (.const 0))) Reads :=
  witnessSafe _ fun k hk e e' he => by
    have h1 := (readsLater hx hk) e e' he
    have h2 := (readsLater hy hk) e e' he
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Witgen.BExpr.eval]
    change x.eval e.toEnvironment = x.eval e'.toEnvironment at h1
    change y.eval e.toEnvironment = y.eval e'.toEnvironment at h2
    exact congrArg₂ (fun a b : Host => #v[if decide (FiniteField.val a < FiniteField.val b) = true
      then (1 : Host) else 0]) h1 h2

theorem subSafe {n x y} (hx : Reads n x) (hy : Reads n y) : Safe n (sub x y) Reads := by
  unfold sub
  apply Safe.bind (borrowSafe hx hy)
  intro k hk c hc
  apply Safe.bind (equalitySafe _ _)
  intro k' hk' _ _
  have hx' := readsLater hx (hk.trans hk')
  have hy' := readsLater hy (hk.trans hk')
  have hlo := minus hx' hy'
  have hhi := minus (minus hy' hx') (constReads k' 1)
  have hb := readsLater hc hk'
  have hr := plus hlo (times hb (constReads k' q))
  apply Safe.bind (exprSafe (plus hlo (times hb (minus hhi hlo))))
  intro l hl d hd
  apply Safe.bind (equalitySafe _ _)
  intro l' hl' _ _
  apply Safe.bind (bitsSafe (readsLater hd hl'))
  intro l'' hl'' _ _
  exact Safe.pure _ fun _ h => readsLater hr (((hl.trans hl').trans hl'').trans h)

theorem mulSafe {n} {x y : Word} (hx : WordReads n x) (hy : WordReads n y) :
    Safe n (mul x y) WordReads := by
  unfold mul
  let input : Var (MulMod.Inputs 4) Host := ⟨x, y, constWord q⟩
  intro k hk
  constructor
  · apply Circuit.subcircuit_computableWitnesses
    refine ⟨?_, MulMod.computableWitnesses params⟩
    intro e e' he
    have eqv (a : Word) (h : WordReads n a) :
        a.map (Expression.eval e.toEnvironment) = a.map (Expression.eval e'.toEnvironment) := by
      ext i hi
      simp only [Vector.getElem_map]
      exact (readsLater (h ⟨_,hi⟩) hk) e e' he
    simp only [circuit_norm, explicit_provable_type, eqv x hx, eqv y hy,
      eqv (constWord q) (constLimbsRead n q)]
  · intro i e e' he
    have hout : (subcircuit (MulMod.circuit params) input).output k =
        varFromOffset (BigInt 4) (k + 4) := by
      simp only [circuit_norm, subcircuit, MulMod.circuit, MulMod.elaborated]
    change (((subcircuit (MulMod.circuit params) input).output k)[i]).eval e.toEnvironment =
      (((subcircuit (MulMod.circuit params) input).output k)[i]).eval e'.toEnvironment
    have hw : (varFromOffset (BigInt 4) (k+4) : Word)[i] = var ⟨k+4+i.val⟩ := by
      obtain ⟨i,hi⟩ := i
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    rw [hout, hw]
    apply he
    have hlen : (subcircuit (MulMod.circuit params) input).localLength k = 1306 := by
      simp only [circuit_norm, subcircuit, MulMod.circuit, MulMod.elaborated, params]
    rw [hlen]
    change k + 4 + i.val < k + 1306
    omega

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Access
