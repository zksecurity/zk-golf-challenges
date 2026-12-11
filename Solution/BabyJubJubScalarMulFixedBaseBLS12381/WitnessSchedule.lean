import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitnessLeaves

/-! Computable witnesses of select, division and the schedule. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Access

theorem wordEval {k : Nat} {x : Word} (hx : WordReads k x) :
    ProverEnvironment.OnlyAccessedBelow k (fun env : ProverEnvironment Host => eval env x) := by
  intro e e' he
  simp only [circuit_norm, explicit_provable_type]
  ext i hi
  simp only [Vector.getElem_map]
  exact hx ⟨i, hi⟩ e e' he

theorem muxLimbSafe {n} {b s t : Wire} (hb : Reads n b) (hs : Reads n s) (ht : Reads n t) :
    Safe n (muxLimb b s t) Reads := by
  unfold muxLimb
  apply Safe.bind (witnessSafe _ fun k hk e e' he => by
    have h1 := (readsLater hb hk) e e' he
    have h2 := (readsLater hs hk) e e' he
    have h3 := (readsLater ht hk) e e' he
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Witgen.BExpr.eval]
    change b.eval e.toEnvironment = b.eval e'.toEnvironment at h1
    change s.eval e.toEnvironment = s.eval e'.toEnvironment at h2
    change t.eval e.toEnvironment = t.eval e'.toEnvironment at h3
    by_cases hb1 : b.eval e.toEnvironment = 1
    · have hb1' : b.eval e'.toEnvironment = 1 := h1 ▸ hb1
      simp [hb1, hb1', h2]
    · have hb1' : ¬ b.eval e'.toEnvironment = 1 := h1 ▸ hb1
      simp [hb1, hb1', h3])
  intro k _ o ho
  apply Safe.bind (equalitySafe _ _)
  intro k' hk' _ _
  exact Safe.pure _ fun _ h => readsLater ho (hk'.trans h)

private theorem word4 {k : Nat} {x y z w : Wire} (hx : Reads k x) (hy : Reads k y)
    (hz : Reads k z) (hw : Reads k w) : WordReads k (#v[x, y, z, w] : Word) := by
  rintro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem selectSafe {n} {b : Wire} {s t : Word} (hb : Reads n b) (hs : WordReads n s)
    (ht : WordReads n t) : Safe n (select b s t) WordReads := by
  unfold select
  apply Safe.bind (muxLimbSafe hb (hs 0) (ht 0))
  intro k0 h0 o0 ho0
  apply Safe.bind (muxLimbSafe (readsLater hb h0) (readsLater (hs 1) h0) (readsLater (ht 1) h0))
  intro k1 h1 o1 ho1
  have h01 := h0.trans h1
  apply Safe.bind (muxLimbSafe (readsLater hb h01) (readsLater (hs 2) h01) (readsLater (ht 2) h01))
  intro k2 h2 o2 ho2
  have h02 := h01.trans h2
  apply Safe.bind (muxLimbSafe (readsLater hb h02) (readsLater (hs 3) h02) (readsLater (ht 3) h02))
  intro k3 h3 o3 ho3
  exact Safe.pure _ fun k hk => word4 (readsLater ho0 (by omega)) (readsLater ho1 (by omega))
    (readsLater ho2 (by omega)) (readsLater ho3 hk)

theorem isZeroSafe {n} {x : Wire} (hx : Reads n x) : Safe n (isZero x) Reads := by
  unfold isZero
  apply Safe.bind (witnessSafe _ fun k hk e e' he => by
    have h1 := (readsLater hx hk) e e' he
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Witgen.BExpr.eval]
    change x.eval e.toEnvironment = x.eval e'.toEnvironment at h1
    by_cases hx0 : x.eval e.toEnvironment = 0
    · have hx0' : x.eval e'.toEnvironment = 0 := h1 ▸ hx0
      simp [hx0, hx0']
    · have hx0' : ¬ x.eval e'.toEnvironment = 0 := h1 ▸ hx0
      simp [hx0', h1])
  intro k hk inv hinv
  have hx' := readsLater hx hk
  apply Safe.bind (exprSafe (minus (constReads k 1) (times hx' hinv)))
  intro k' hk' z hz
  apply Safe.bind (equalitySafe _ _)
  intro k'' hk'' _ _
  apply Safe.bind (equalitySafe _ _)
  intro k''' hk''' _ _
  exact Safe.pure _ fun _ h => readsLater hz ((hk''.trans hk''').trans h)

theorem quotientSafe {n} {ns ds : Wire} (hns : Reads n ns) (hds : Reads n ds) :
    Safe n (witnessIR (fields 4) (quotientIR ns ds)) WordReads := by
  intro k hk
  constructor
  · intro e e'
    exact ⟨fun h => eval_quotientIR_congr ns ds (readsLater hns hk e e' h)
      (readsLater hds hk e e' h), trivial⟩
  · intro i e e' he
    change (Expression.eval e.toEnvironment (varFromOffset (fields 4) k)[i]) =
      Expression.eval e'.toEnvironment (varFromOffset (fields 4) k)[i]
    have hw : (varFromOffset (fields 4) k : Word)[i] = var ⟨k + i.val⟩ := by
      obtain ⟨i, hi⟩ := i
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hw]
    apply he
    change k + i.val < k + 4
    omega

theorem normalizeSafe {n} {x : Word} (hx : WordReads n x) :
    Safe n (assertion (Normalize.circuit params) x) (fun _ _ => True) := by
  intro k hk
  refine ⟨?_, trivial⟩
  have hcw := Normalize.computableWitness params k x (wordEval (wordLater hx hk))
  intro e e'
  change FlatOperation.forAll k _ (((Normalize.circuit params).toSubcircuit k x).ops.toFlat) ∧ True
  constructor
  · unfold FormalAssertion.toSubcircuit
    rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
    exact hcw e e'
  · trivial

theorem lessThanSafe {n} {x : Word} (hx : WordReads n x) :
    Safe n (assertion (LessThan.circuit params) ⟨x, constWord q⟩) (fun _ _ => True) := by
  intro k hk
  refine ⟨?_, trivial⟩
  have hcw := LessThan.computableWitness params k ⟨x, constWord q⟩ (by
    intro e e' he
    have h1 := wordEval (wordLater hx hk) e e' he
    have h2 := wordEval (constLimbsRead k q) e e' he
    simp only [circuit_norm, explicit_provable_type] at h1 h2 ⊢
    rw [h1, h2]
    exact ⟨rfl, rfl⟩)
  intro e e'
  change FlatOperation.forAll k _
    (((LessThan.circuit params).toSubcircuit k ⟨x, constWord q⟩).ops.toFlat) ∧ True
  constructor
  · unfold FormalAssertion.toSubcircuit
    rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
    exact hcw e e'
  · trivial

theorem witnessedMulSafe {n} {a b : Word} (ha : WordReads n a) (hb : WordReads n b) :
    Safe n (MulMod.witnessedMul a b) (fun k Pc => ∀ i : Fin 7, Reads k Pc[i]) := by
  intro k hk
  constructor
  · intro e e'
    unfold Operations.ComputableWitnesses Operations.forAllFlat
    simp only [MulMod.witnessedMul, circuit_norm]
    refine ⟨fun h => ?_, ?_⟩
    · simp only [Witgen.WitgenIR.eval, Witgen.VExpr.eval, Vector.map_ofFn]
      congr 1
      funext t
      have h1 := (wordLater ha hk ⟨t.val / 4, by omega⟩) e e' h
      have h2 := (wordLater hb hk ⟨t.val % 4, by omega⟩) e e' h
      simp only [Fin.getElem_fin] at h1 h2
      change a[t.val / 4].eval e.toEnvironment = a[t.val / 4].eval e'.toEnvironment at h1
      change b[t.val % 4].eval e.toEnvironment = b[t.val % 4].eval e'.toEnvironment at h2
      show a[t.val / 4].eval e.toEnvironment * b[t.val % 4].eval e.toEnvironment =
        a[t.val / 4].eval e'.toEnvironment * b[t.val % 4].eval e'.toEnvironment
      rw [h1, h2]
    · rw [show 4 * 4 + k = k + 4 * 4 by ring, Circuit.forEach.forAll]
      intro i
      simp only [circuit_norm]
  · intro i e e' he
    have hl : (MulMod.witnessedMul a b).localLength k = 16 := MulMod.witnessedMul_circuit_localLength a b k
    rw [hl] at he
    have hv := MulMod.map_eval_bigIntMulVars_varFromOffset_agree (m := 4) (ppOff := k) he (le_refl _)
    have hc := congrArg (fun v : Vector Host 7 => v[i.val]) hv
    simp only [Vector.getElem_map] at hc
    change ((MulMod.witnessedMul a b k).1[i]).eval e.toEnvironment = ((MulMod.witnessedMul a b k).1[i]).eval e'.toEnvironment
    rw [MulMod.witnessedMul_output k a b]
    exact hc
theorem kWitnessSafe {n} {a b : Word} (ha : WordReads n a) (hb : WordReads n b) :
    Safe n (witnessVectorProgram 4 (MulMod.qWitness params.B a b (constWord q))) WordReads := by
  intro k hk
  constructor
  · intro e e'
    refine ⟨fun h => MulMod.eval_toIR_qWitness_congr (by decide) a b (constWord q)
      (fun j hj => (wordLater ha hk ⟨j, hj⟩) e e' h) (fun j hj => (wordLater hb hk ⟨j, hj⟩) e e' h)
      (fun j hj => (constLimbsRead k q ⟨j, hj⟩) e e' h), trivial⟩
  · intro i e e' he
    change (Expression.eval e.toEnvironment (varFromOffset (fields 4) k)[i]) =
      Expression.eval e'.toEnvironment (varFromOffset (fields 4) k)[i]
    have hw : (varFromOffset (fields 4) k : Word)[i] = var ⟨k + i.val⟩ := by
      obtain ⟨i, hi⟩ := i
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hw]
    apply he
    change k + i.val < k + 4
    omega

theorem eqViaCarriesSafe {n} {lhs rhs : Vector Wire 7} (hl : ∀ i : Fin 7, Reads n lhs[i])
    (hr : ∀ i : Fin 7, Reads n rhs[i]) :
    Safe n (assertion (EqViaCarries.circuit params) ⟨lhs, rhs⟩) (fun _ _ => True) := by
  intro k hk
  refine ⟨?_, trivial⟩
  have vec (v : Vector Wire 7) (hv : ∀ i : Fin 7, Reads n v[i]) (e e' : ProverEnvironment Host)
      (he : e.AgreesBelow k e') :
      v.map (Expression.eval e.toEnvironment) = v.map (Expression.eval e'.toEnvironment) := by
    ext i hi
    simp only [Vector.getElem_map]
    exact (readsLater (hv ⟨i, hi⟩) hk) e e' he
  have hcw := EqViaCarries.computableWitness params k ⟨lhs, rhs⟩ (by
    intro e e' he
    simp only [circuit_norm, eval_eqInputs, vec lhs hl e e' he, vec rhs hr e e' he])
  intro e e'
  change FlatOperation.forAll k _
    (((EqViaCarries.circuit params).toSubcircuit k ⟨lhs, rhs⟩).ops.toFlat) ∧ True
  constructor
  · unfold FormalAssertion.toSubcircuit
    rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
    exact hcw e e'
  · trivial

theorem productCheckSafe {n} {a b r : Word} (ha : WordReads n a) (hb : WordReads n b)
    (hr : WordReads n r) : Safe n (productCheck a b r) (fun _ _ => True) := by
  unfold productCheck
  apply Safe.bind (kWitnessSafe ha hb)
  intro k1 h1 k hk
  apply Safe.bind (normalizeSafe hk)
  intro k2 h2 _ _
  apply Safe.bind (witnessedMulSafe (wordLater ha (by omega)) (wordLater hb (by omega)))
  intro k3 h3 Pc hPc
  apply Safe.bind (witnessedMulSafe (wordLater hk (by omega)) (constLimbsRead _ _))
  intro k4 h4 Sqn hSqn
  refine eqViaCarriesSafe (fun i => readsLater (hPc i) h4) fun i => ?_
  by_cases h : i.val < 4
  · rw [Fin.getElem_fin, sumLow_low Sqn r ⟨i.val, h⟩]
    exact plus (hSqn i) (readsLater (hr ⟨i.val, h⟩) (by omega))
  · rw [Fin.getElem_fin, sumLow_high Sqn r i.val i.isLt (by omega)]
    exact hSqn i

theorem divSafe {n} {num den : Wire} (hn : Reads n num) (hd : Reads n den) :
    Safe n (div num den) WordReads := by
  unfold div
  apply Safe.bind (isZeroSafe hd)
  intro k1 h1 z hz
  have hn1 := readsLater hn h1
  apply Safe.bind (exprSafe (minus hn1 (times hz hn1)))
  intro k2 h2 ns hns
  apply Safe.bind (equalitySafe _ _)
  intro k3 h3 _ _
  have hds : ∀ k, k1 ≤ k → Reads k (den + z) := fun k hk =>
    plus (readsLater hd (h1.trans hk)) (readsLater hz hk)
  apply Safe.bind (quotientSafe (readsLater hns h3) (hds _ (h2.trans h3)))
  intro k4 h4 out hout
  apply Safe.bind (normalizeSafe hout)
  intro k5 h5 _ _
  apply Safe.bind (lessThanSafe (wordLater hout h5))
  intro k6 h6 _ _
  apply Safe.bind (unpackSafe (hds _ (by omega)))
  intro k7 h7 dl hdl
  apply Safe.bind (unpackSafe (readsLater hns (by omega)))
  intro k8 h8 nl hnl
  apply Safe.bind (productCheckSafe (wordLater hdl h8) (wordLater hout (by omega)) hnl)
  intro k9 h9 _ _
  exact Safe.pure _ fun k hk => wordLater hout (by omega)

/-- Both coordinates of a limb point read only cells below `k`. -/
def PointReads (k : Nat) (P : Word × Word) : Prop := WordReads k P.1 ∧ WordReads k P.2

theorem pointLater {n k} {P : Word × Word} (h : PointReads n P) (hk : n ≤ k) : PointReads k P :=
  ⟨wordLater h.1 hk, wordLater h.2 hk⟩

theorem edwardsAddSafe {n} {P Q : Word × Word} (hP : PointReads n P) (hQ : PointReads n Q) :
    Safe n (Schedule.edwardsAdd arithmetic P Q) PointReads := by
  unfold Schedule.edwardsAdd
  apply Safe.bind (mulSafe hP.1 hQ.2)
  intro k1 h1 beta hbeta
  apply Safe.bind (mulSafe (wordLater hP.2 h1) (wordLater hQ.1 h1))
  intro k2 h2 gamma hgamma
  apply Safe.bind (mulSafe (wordLater hP.1 (by omega)) (wordLater hQ.1 (by omega)))
  intro k3 h3 xx hxx
  apply Safe.bind (mulSafe (wordLater hP.2 (by omega)) (wordLater hQ.2 (by omega)))
  intro k4 h4 yy hyy
  apply Safe.bind (mulSafe (wordLater hxx h4) hyy)
  intro k5 h5 tau htau
  apply Safe.bind (mulSafe htau (constLimbsRead _ _))
  intro k6 h6 dtau hdtau
  apply Safe.bind (mulSafe (wordLater hxx (by omega)) (constLimbsRead _ _))
  intro k7 h7 axx haxx
  apply Safe.bind (addSafe (packReads (wordLater hbeta (by omega)))
    (packReads (wordLater hgamma (by omega))))
  intro k8 h8 num1 hnum1
  apply Safe.bind (addSafe (constReads _ _) (packReads (wordLater hdtau (by omega))))
  intro k9 h9 den1 hden1
  apply Safe.bind (subSafe (packReads (wordLater hyy (by omega)))
    (packReads (wordLater haxx (by omega))))
  intro k10 h10 num2 hnum2
  apply Safe.bind (subSafe (constReads _ _) (packReads (wordLater hdtau (by omega))))
  intro k11 h11 den2 hden2
  apply Safe.bind (divSafe (readsLater hnum1 (by omega)) (readsLater hden1 (by omega)))
  intro k12 h12 x hx
  apply Safe.bind (divSafe (readsLater hnum2 (by omega)) (readsLater hden2 (by omega)))
  intro k13 h13 y hy
  exact Safe.pure _ fun k hk => ⟨wordLater hx (by omega), wordLater hy hk⟩

theorem edwardsDoubleSafe {n} {P : Word × Word} (hP : PointReads n P) :
    Safe n (Schedule.edwardsDouble arithmetic P) PointReads := by
  unfold Schedule.edwardsDouble
  apply Safe.bind (mulSafe hP.1 hP.2)
  intro k1 h1 beta hbeta
  apply Safe.bind (mulSafe (wordLater hP.1 h1) (wordLater hP.1 h1))
  intro k2 h2 xx hxx
  apply Safe.bind (mulSafe (wordLater hP.2 (by omega)) (wordLater hP.2 (by omega)))
  intro k3 h3 yy hyy
  apply Safe.bind (mulSafe (wordLater hxx h3) hyy)
  intro k4 h4 tau htau
  apply Safe.bind (mulSafe htau (constLimbsRead _ _))
  intro k5 h5 dtau hdtau
  apply Safe.bind (mulSafe (wordLater hxx (by omega)) (constLimbsRead _ _))
  intro k6 h6 axx haxx
  apply Safe.bind (addSafe (packReads (wordLater hbeta (by omega)))
    (packReads (wordLater hbeta (by omega))))
  intro k7 h7 num1 hnum1
  apply Safe.bind (addSafe (constReads _ _) (packReads (wordLater hdtau (by omega))))
  intro k8 h8 den1 hden1
  apply Safe.bind (subSafe (packReads (wordLater hyy (by omega)))
    (packReads (wordLater haxx (by omega))))
  intro k9 h9 num2 hnum2
  apply Safe.bind (subSafe (constReads _ _) (packReads (wordLater hdtau (by omega))))
  intro k10 h10 den2 hden2
  apply Safe.bind (divSafe (readsLater hnum1 (by omega)) (readsLater hden1 (by omega)))
  intro k11 h11 x hx
  apply Safe.bind (divSafe (readsLater hnum2 (by omega)) (readsLater hden2 (by omega)))
  intro k12 h12 y hy
  exact Safe.pure _ fun k hk => ⟨wordLater hx (by omega), wordLater hy hk⟩

theorem stepSafe {n} {P acc : Word × Word} {b : Wire} (hP : PointReads n P)
    (hacc : PointReads n acc) (hb : Reads n b) :
    Safe n (Schedule.step arithmetic P acc b) PointReads := by
  unfold Schedule.step
  apply Safe.bind (edwardsDoubleSafe hacc)
  intro k1 h1 D hD
  apply Safe.bind (edwardsAddSafe hD (pointLater hP h1))
  intro k2 h2 S hS
  apply Safe.bind (selectSafe (readsLater hb (by omega)) hS.1 (wordLater hD.1 h2))
  intro k3 h3 x hx
  apply Safe.bind (selectSafe (readsLater hb (by omega)) (wordLater hS.2 h3)
    (wordLater hD.2 (by omega)))
  intro k4 h4 y hy
  exact Safe.pure _ fun k hk => ⟨wordLater hx (by omega), wordLater hy hk⟩

private theorem foldSafe {P : Word × Word} :
    ∀ (bits : List Wire) {n : Nat} {acc : Word × Word}, (∀ b ∈ bits, Reads n b) →
      PointReads n P → PointReads n acc →
      Safe n (bits.foldlM (fun a b => Schedule.step arithmetic P a b) acc) PointReads
  | [], _, _, _, _, hacc => Safe.pure _ fun _ hk => pointLater hacc hk
  | b :: bs, _, _, hb, hP, hacc => by
    rw [List.foldlM_cons]
    exact Safe.bind (stepSafe hP hacc (hb b List.mem_cons_self)) fun k hk R hR =>
      foldSafe bs (fun c hc => readsLater (hb c (List.mem_cons_of_mem _ hc)) hk)
        (pointLater hP hk) hR

theorem scalarMulSafe {n} {k : Wire} {P : Word × Word} (hk : Reads n k) (hP : PointReads n P) :
    Safe n (scalarMul k P) (fun m R => Reads m R.1 ∧ Reads m R.2) := by
  unfold scalarMul
  apply Safe.bind (bitsSafe hk)
  intro k1 h1 bits hbits
  have hb : ∀ b ∈ bits.toList.reverse, Reads k1 b := by
    intro b hb
    rw [List.mem_reverse, Vector.mem_toList_iff, Vector.mem_iff_getElem] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact hbits ⟨j, hj⟩
  apply Safe.bind (foldSafe _ hb (pointLater hP h1)
    ⟨constLimbsRead _ _, constLimbsRead _ _⟩)
  intro k2 h2 R hR
  exact Safe.pure _ fun m hm => ⟨packReads (wordLater hR.1 hm), packReads (wordLater hR.2 hm)⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline.Access
