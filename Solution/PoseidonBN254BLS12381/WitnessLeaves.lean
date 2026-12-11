import Solution.PoseidonBN254BLS12381.Baseline

namespace Solution.PoseidonBN254BLS12381.Baseline.Access
open Solution.PoseidonBN254BLS12381
variable {α β : Type}

def Reads (n : Nat) (x : Wire) :=
  ProverEnvironment.OnlyAccessedBelow n fun env : ProverEnvironment Host => x.eval env.toEnvironment
def WordReads (n : Nat) (x : Word) := ∀ i : Fin 4, Reads n x[i]

def Safe (n : Nat) (c : Circuit Host α) (p : Nat → α → Prop) := ∀ k, n ≤ k →
  c.ComputableWitnesses k ∧ p (k + c.localLength k) (c.output k)

theorem readsLater {n k x} (h : Reads n x) (hk : n ≤ k) : Reads k x :=
  fun a b hab => h a b (ProverEnvironment.agreesBelow_of_le hab hk)
theorem wordLater {n k x} (h : WordReads n x) (hk : n ≤ k) : WordReads k x := fun i => readsLater (h i) hk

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

theorem constReads (n k : Nat) : Reads n (constWire k) := fun _ _ _ => rfl
theorem constLimbsRead (n k : Nat) : WordReads n (constWord k) := by
  intro i; simp only [constWord, Fin.getElem_fin, Vector.getElem_ofFn]; apply constReads

private theorem plus {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a+b) :=
  fun e e' h => congrArg₂ (· + ·) (ha e e' h) (hb e e' h)
private theorem times {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a*b) :=
  fun e e' h => congrArg₂ (· * ·) (ha e e' h) (hb e e' h)
private theorem minus {n a b} (ha : Reads n a) (hb : Reads n b) : Reads n (a-b) :=
  fun e e' h => by
    change (a-b).eval e.toEnvironment = (a-b).eval e'.toEnvironment
    rw [eval_sub, eval_sub]
    exact congrArg₂ (· - ·) (ha e e' h) (hb e e' h)

private theorem foldReads {n m : Nat} (f : Wire → Fin m → Wire) (a : Wire)
    (ha : Reads n a) (h : ∀ z i, Reads n z → Reads n (f z i)) :
    Reads n (Fin.foldl m f a) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact h _ _ (ih (fun z i => f z i.castSucc) fun z i => h z i.castSucc)

private theorem bitsSafe {n x} (hx : Reads n x) : Safe n (Gadgets.toBits 254 (by decide) x)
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
    Safe n (Circuit.witnessField (.ite (.flt (.expr (x+y)) (.expr (constWire ZkGolfPoseidon.modulus))) (.const 0) (.const 1))) Reads := by
  intro k hk
  constructor
  · intro e e'
    refine ⟨?_, trivial⟩
    intro he
    have hh := (readsLater (plus hx hy) hk) e e' he
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Witgen.BExpr.eval]
    change (x+y).eval e.toEnvironment = (x+y).eval e'.toEnvironment at hh
    exact congrArg (fun z : Host =>
      #v[if decide (FiniteField.val z < FiniteField.val ((constWire ZkGolfPoseidon.modulus).eval e.toEnvironment)) = true then (0 : Host) else 1]) hh
  · intro e e' he
    exact he k (by change k < k+1; omega)

private theorem equalitySafe {n} (a b : Wire) :
    Safe n (a === b) (fun _ _ => True) := fun _ _ => ⟨fun _ _ => by
  simp only [Operations.ComputableWitnesses, Operations.forAllFlat, circuit_norm, Operations.forAll]
  unfold FormalAssertion.toSubcircuit
  rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
  simp only [circuit_norm, Gadgets.Equality.main, Operations.forAllFlat], trivial⟩

private theorem exprSafe {n} {a : Wire} (ha : Reads n a) :
    Safe n (Circuit.witnessField (.expr a)) Reads := by
  intro k hk
  constructor
  · intro e e'
    refine ⟨fun h => ?_, trivial⟩
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval]
    exact congrArg (fun x : Host => #v[x]) (readsLater ha hk e e' h)
  · intro e e' he
    exact he k (by change k < k+1; omega)

theorem addSafe {n x y} (hx : Reads n x) (hy : Reads n y) : Safe n (add x y) Reads := by
  unfold add
  apply Safe.bind (carrySafe hx hy)
  intro k hk c hc
  apply Safe.bind (equalitySafe _ _)
  intro k' hk' _ _
  have hs := readsLater (plus hx hy) (hk.trans hk')
  have hq := constReads k' ZkGolfPoseidon.modulus
  have hlo := minus (constReads k' (ZkGolfPoseidon.modulus-1)) hs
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

theorem mulSafe {n} {x y : Word} (hx : WordReads n x) (hy : WordReads n y) :
    Safe n (mulWords x y) Reads := by
  unfold mulWords
  let input : Var (MulMod.Inputs 4) Host := ⟨x, y, constWord ZkGolfPoseidon.modulus⟩
  apply Safe.bind (c := subcircuit (MulMod.circuit params) input) (p := WordReads)
  · intro k hk
    constructor
    · apply Circuit.subcircuit_computableWitnesses
      refine ⟨?_, MulMod.computableWitnesses params⟩
      intro e e' he
      have eqv (a : Word) (h : WordReads n a) :
          a.map (Expression.eval e.toEnvironment) = a.map (Expression.eval e'.toEnvironment) := by
        ext i hi
        simp only [Vector.getElem_map]
        exact (readsLater (h ⟨_,hi⟩) hk) e e' he
      simp only [input, circuit_norm, explicit_provable_type, eqv x hx, eqv y hy,
        eqv (constWord ZkGolfPoseidon.modulus) (constLimbsRead n ZkGolfPoseidon.modulus)]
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
  · intro k _ r hr
    apply Safe.pure
    intro j hj
    exact foldReads _ _ (constReads _ 0) fun z i hz =>
      plus hz (times (constReads j _) (readsLater (hr i) hj))

end Solution.PoseidonBN254BLS12381.Baseline.Access
