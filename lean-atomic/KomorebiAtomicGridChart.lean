import KomorebiAtomicCharts
import KomorebiLp.FiniteSplit
import TransitiveOperators.SeqSpace.StepLemmas

/-! Identify the first, middle, and last slots of the signed grid with the
triples of the weighted atomic construction. -/

open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Flatten the middle grid into consecutive coordinates without changing
its norm, then use the existing difference-coordinate chart. -/
theorem exists_grid_coordStep (d m : ℕ) {a w : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    ∃ (G' : FinLp p (Fin (d + d + m * d)) ≃L[ℂ] FinLp p (Fin (d + d + m * d)))
      (S : SeqStep p a w (FinLp p (Fin d)) (PiLp p (fun _ : Fin m => FinLp p (Fin d)))
        (FinLp p (Fin (d + d + m * d))) (fun x => ‖G x‖) (fun x => ‖G' x‖)),
      ∀ x, S.Jlin x = zeroExt p x := by
  let L : PiLp p (fun _ : Fin m => FinLp p (Fin d)) ≃ₗᵢ[ℂ] FinLp p (Fin (m * d)) :=
    (LinearIsometryEquiv.piLpCurry ℂ p (fun (_ : Fin m) (_ : Fin d) => ℂ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ
        ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv))
  obtain ⟨G', S, hS, -, -⟩ := exists_seqCoordStep p ha0 ha1 hw (k := m * d) G
  let I := LinearEquiv.refl ℂ (FinLp p (Fin d))
  let P := I.prodCongr (L.symm.toLinearEquiv.prodCongr I)
  let S' : SeqStep p a w _ _ _ (fun x => ‖G x‖) (fun x => ‖G' x‖) :=
    { equiv := S.equiv.trans P
      norm_eq := fun z => by
        change ‖z‖ = pcomb p ‖(S.equiv z).2.2‖
          (w * ‖G ((S.equiv z).1 - (S.equiv z).2.2)‖) ‖L.symm (S.equiv z).2.1‖
        rw [LinearIsometryEquiv.norm_map]
        exact S.norm_eq z
      ny_eq := fun z => by
        change ‖G' z‖ = pcomb p (pw p a * ‖G (S.equiv z).1‖)
          (pw p (1 - a) * ‖G (S.equiv z).2.2‖) ‖L.symm (S.equiv z).2.1‖
        rw [LinearIsometryEquiv.norm_map]
        exact S.ny_eq z }
  refine ⟨G', S', fun x => ?_⟩
  rw [← hS x, SeqStep.Jlin_apply, SeqStep.Jlin_apply]
  change S.equiv.symm (x, L 0, x) = S.equiv.symm (x, 0, x)
  rw [map_zero]

/-- Split the first and last slots off a finite grid of `m + 2` slots. -/
noncomputable def gridSplit (m : ℕ) :
    PiLp p (fun _ : Fin (m + 2) => E) ≃ₗ[ℂ] E × PiLp p (fun _ : Fin m => E) × E where
  toFun x := (x 0, WithLp.toLp p (fun i => x i.castSucc.succ), x (Fin.last (m + 1)))
  invFun x := WithLp.toLp p (Fin.cons x.1 (Fin.snoc (WithLp.ofLp x.2.1) x.2.2))
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  right_inv x := by
    rcases x with ⟨u, c, v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext j
      simp
    · simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_gridSplit {m : ℕ} (hp : p ≠ ⊤) (x : PiLp p (fun _ : Fin (m + 2) => E)) :
    ‖x‖ = pcomb p ‖(gridSplit m x).1‖ ‖(gridSplit m x).2.2‖ ‖(gridSplit m x).2.1‖ := by
  have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  let c : PiLp p (fun _ : Fin m => E) := (gridSplit m x).2.1
  have hc : ‖c‖ ^ p.toReal = ∑ i : Fin m, ‖x i.castSucc.succ‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
      (norm_nonneg _) _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    rfl
  change ‖x‖ = ‖WithLp.toLp p ![‖x 0‖, ‖x (Fin.last (m + 1))‖, ‖c‖]‖
  rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_three]
  rw [Fin.succ_last]
  change _ = ‖(‖x 0‖ : ℝ)‖ ^ p.toReal + ‖(‖x (Fin.last (m + 1))‖ : ℝ)‖ ^ p.toReal +
    ‖(‖c‖ : ℝ)‖ ^ p.toReal
  simp only [Real.norm_eq_abs, abs_norm, hc]
  ring

/-- The signed grid's endpoint action is diagonal in the three slots. -/
theorem gridSplit_endpoints {m : ℕ} (A B : E →L[ℂ] E)
    (x : PiLp p (fun _ : Fin (m + 2) => E)) :
    gridSplit m (KomorebiLp.FiniteSplit.endpoints (N := m + 1) (p := p) A B x) =
      (A (gridSplit m x).1, 0, B (gridSplit m x).2.2) := by
  have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change KomorebiLp.FiniteSplit.endpoints (N := m + 1) (p := p) A B x 0 = A (x 0)
    simp [KomorebiLp.FiniteSplit.endpoints, KomorebiLp.SlotOperators.diag_apply]
  · ext i
    have hi : i.castSucc.succ ≠ Fin.last (m + 1) := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    change KomorebiLp.FiniteSplit.endpoints (N := m + 1) (p := p) A B x i.castSucc.succ = 0
    simp [KomorebiLp.FiniteSplit.endpoints, KomorebiLp.SlotOperators.diag_apply, hi]
  · change KomorebiLp.FiniteSplit.endpoints (N := m + 1) (p := p) A B x
      (Fin.last (m + 1)) = B (x (Fin.last (m + 1)))
    simp [KomorebiLp.FiniteSplit.endpoints, KomorebiLp.SlotOperators.diag_apply, hlast]

/-- Under the weighted chart the grid's two-endpoint reference agrees
exactly with the diagonal reference used by the atomic recurrence. -/
theorem transport_grid_endpoints [FiniteDimensional ℂ E] {a w : ℝ} {m : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ny : E → ℝ} {ny' : F → ℝ}
    (S : SeqStep p a w E (PiLp p (fun _ : Fin m => E)) F ny ny') (A B : E →L[ℂ] E) :
    let J := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
    J.toContinuousLinearMap.comp
      ((KomorebiLp.FiniteSplit.endpoints A B).comp J.symm.toContinuousLinearMap) = S.diag A 0 B := by
  dsimp only
  let J := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
  have hcoord (x) : S.equiv (J x) = gridSplit m x := S.equiv.apply_symm_apply _
  ext z
  apply S.equiv.injective
  rw [SeqStep.diag_apply]
  change S.equiv (J (KomorebiLp.FiniteSplit.endpoints A B (J.symm z))) =
    S.equiv (S.equiv.symm (A (S.fst z), (0 : _ →L[ℂ] _) (S.mid z), B (S.lst z)))
  rw [hcoord, gridSplit_endpoints, LinearEquiv.apply_symm_apply, zero_apply]
  have hz : gridSplit m (J.symm z) = S.equiv z := by
    rw [← hcoord, J.apply_symm_apply]
  rw [hz]
  rfl

/-- Conjugation from the unweighted grid to the weighted coordinate chart
carries operator errors to both chart norms with a uniform factor. -/
theorem exists_transport_grid_error [FiniteDimensional ℂ E] (hp : p ≠ ⊤)
    {a w : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : E ≃L[ℂ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] (G' : F ≃L[ℂ] F)
      (S : SeqStep p a w E (PiLp p (fun _ : Fin m => E)) F (fun x => ‖G x‖) (fun x => ‖G' x‖))
      (D : PiLp p (fun _ : Fin (m + 2) => E) →L[ℂ] PiLp p (fun _ : Fin (m + 2) => E)),
      let J := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
      let D' := J.toContinuousLinearMap.comp (D.comp J.symm.toContinuousLinearMap)
      ‖D'‖ ≤ C * ‖D‖ ∧ ∀ z, ‖G' (D' z)‖ ≤ C * ‖D‖ * ‖G' z‖ := by
  obtain ⟨C, hC, hChart⟩ := exists_uniform_chart_operator_bound (p := p) ha0 ha1 hw G
  refine ⟨C * 3, by positivity, ?_⟩
  intro m F _ _ _ G' S D
  dsimp only
  let V := PiLp p (fun _ : Fin (m + 2) => E)
  let J : V ≃L[ℂ] F := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
  let D' := J.toContinuousLinearMap.comp (D.comp J.symm.toContinuousLinearMap)
  let total (x : V) := ‖(gridSplit m x).1‖ + ‖(gridSplit m x).2.2‖ + ‖(gridSplit m x).2.1‖
  have htotal (x : V) : total x ≤ 3 * ‖x‖ := by
    rw [norm_gridSplit hp]
    have h₁ := abs_le_pcomb_left (p := p) ‖(gridSplit m x).1‖ ‖(gridSplit m x).2.2‖ ‖(gridSplit m x).2.1‖
    have h₂ := abs_le_pcomb_mid (p := p) ‖(gridSplit m x).1‖ ‖(gridSplit m x).2.2‖ ‖(gridSplit m x).2.1‖
    have h₃ := abs_le_pcomb_right (p := p) ‖(gridSplit m x).1‖ ‖(gridSplit m x).2.2‖ ‖(gridSplit m x).2.1‖
    simp only [abs_norm] at h₁ h₂ h₃
    dsimp only [total]
    linarith
  have hnorm (x : V) : ‖x‖ ≤ total x := by
    rw [norm_gridSplit hp]
    exact pcomb_le_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hcoord (x : V) : S.equiv (J x) = gridSplit m x :=
    S.equiv.apply_symm_apply _
  have hsum (x : V) : ‖S.fst (J x)‖ + ‖S.lst (J x)‖ + ‖S.mid (J x)‖ = total x := by
    simp only [SeqStep.fst, SeqStep.lst, SeqStep.mid, hcoord, total]
  have hmove (z : F) :
      ‖S.fst (D' z)‖ + ‖S.lst (D' z)‖ + ‖S.mid (D' z)‖ ≤
        (3 * ‖D‖) * (‖S.fst z‖ + ‖S.lst z‖ + ‖S.mid z‖) := by
    let x := J.symm z
    change ‖S.fst (J (D x))‖ + ‖S.lst (J (D x))‖ + ‖S.mid (J (D x))‖ ≤ _
    have hInput := hsum x
    rw [show J x = z from J.apply_symm_apply z] at hInput
    rw [hsum, hInput]
    calc
      _ ≤ 3 * ‖D x‖ := htotal _
      _ ≤ 3 * (‖D‖ * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_opNorm x) (by norm_num)
      _ = (3 * ‖D‖) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm x) (by positivity)
  obtain ⟨hOrd, hAux⟩ := hChart G' S D' (by positivity : 0 ≤ 3 * ‖D‖) hmove
  refine ⟨?_, fun z => ?_⟩
  · change ‖D'‖ ≤ _
    calc
      _ ≤ C * (3 * ‖D‖) := hOrd
      _ = _ := by ring
  · change ‖G' (D' z)‖ ≤ _
    calc
      _ ≤ C * (3 * ‖D‖) * ‖G' z‖ := hAux z
      _ = _ := by ring

/-- An approximation to any endpoint action in the signed grid gives an
approximation to the corresponding weighted diagonal in both chart norms. -/
theorem exists_transport_grid_reference [FiniteDimensional ℂ E] (hp : p ≠ ⊤)
    {a w : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : E ≃L[ℂ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] (G' : F ≃L[ℂ] F)
      (S : SeqStep p a w E (PiLp p (fun _ : Fin m => E)) F (fun x => ‖G x‖) (fun x => ‖G' x‖))
      (A B : E →L[ℂ] E)
      (T : PiLp p (fun _ : Fin (m + 2) => E) →L[ℂ] PiLp p (fun _ : Fin (m + 2) => E)),
      let J := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
      let T' := J.toContinuousLinearMap.comp (T.comp J.symm.toContinuousLinearMap)
      let gap := ‖T - KomorebiLp.FiniteSplit.endpoints A B‖
      ‖T' - S.diag A 0 B‖ ≤ C * gap ∧
        ∀ z, ‖G' ((T' - S.diag A 0 B) z)‖ ≤ C * gap * ‖G' z‖ := by
  obtain ⟨C, hC, hmove⟩ := exists_transport_grid_error hp ha0 ha1 hw G
  refine ⟨C, hC, ?_⟩
  intro m F _ _ _ G' S A B T
  dsimp only
  let V := PiLp p (fun _ : Fin (m + 2) => E)
  let J : V ≃L[ℂ] F := ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv
  let transport (D : V →L[ℂ] V) := J.toContinuousLinearMap.comp (D.comp J.symm.toContinuousLinearMap)
  let R : V →L[ℂ] V := KomorebiLp.FiniteSplit.endpoints A B
  have hdiag : transport R = S.diag A 0 B := transport_grid_endpoints S A B
  have hsub : transport (T - R) = transport T - S.diag A 0 B := by
    rw [← hdiag]
    ext z
    change J ((T - R) (J.symm z)) = J (T (J.symm z)) - J (R (J.symm z))
    rw [sub_apply, map_sub]
  obtain ⟨h₁, h₂⟩ := hmove m G' S (T - R)
  change ‖transport (T - R)‖ ≤ _ at h₁
  change ∀ z, ‖G' (transport (T - R) z)‖ ≤ _ at h₂
  rw [hsub] at h₁ h₂
  exact ⟨h₁, h₂⟩

end KomorebiAtomic

#print axioms KomorebiAtomic.norm_gridSplit
#print axioms KomorebiAtomic.exists_grid_coordStep
#print axioms KomorebiAtomic.transport_grid_endpoints
#print axioms KomorebiAtomic.exists_transport_grid_error
#print axioms KomorebiAtomic.exists_transport_grid_reference
