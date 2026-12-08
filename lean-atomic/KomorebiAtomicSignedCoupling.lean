import KomorebiAtomicGridChart
import KomorebiLp.AtomicFinite

/-! Install the finite signed successor in the actual and auxiliary coordinates
of the weighted atomic recurrence. -/

noncomputable section

open Polynomial Module
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators KomorebiLp.AtomicFinite KomorebiLp.AtomicLinearSplit

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {a w : ℝ}

theorem exists_uniform_step_comparisons
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : E ≃L[ℂ] E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
        [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
        (G' : F ≃L[ℂ] F) (S : SeqStep p a w E M F (fun x => ‖G x‖) (fun x => ‖G' x‖)),
        (∀ x, ‖G' x‖ ≤ C * ‖x‖) ∧ (∀ x, ‖x‖ ≤ C * ‖G' x‖) ∧
        (∀ x, ‖S.fst x‖ ≤ C * ‖x‖) ∧ (∀ x, ‖S.lst x‖ ≤ C * ‖x‖) ∧
        (∀ u c v, ‖S.tri u c v‖ ≤ C * (‖u‖ + ‖c‖ + ‖v‖)) := by
  obtain ⟨A, B, hA, hB, hChart⟩ := exists_uniform_chart_bounds (p := p) ha0 ha1 hw G
  let C := max (A * B) (max A B)
  have hAB : A * B ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨C, hA.le.trans hAC, ?_⟩
  intro M F _ _ _ _ _ _ G' S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨-, h₁, h₂, -⟩ := hChart G' S x
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ hA.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAB (norm_nonneg _)))
  · intro x
    obtain ⟨h₁, -, -, h₂⟩ := hChart G' S x
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hA.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAB (norm_nonneg _)))
  · intro x
    have h := (hChart G' S x).2.1
    exact (show ‖S.fst x‖ ≤ B * ‖x‖ by linarith [norm_nonneg (S.lst x), norm_nonneg (S.mid x)]).trans
      (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
  · intro x
    have h := (hChart G' S x).2.1
    exact (show ‖S.lst x‖ ≤ B * ‖x‖ by linarith [norm_nonneg (S.fst x), norm_nonneg (S.mid x)]).trans
      (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
  · intro u c v
    have h := (hChart G' S (S.tri u c v)).1
    simp only [SeqStep.fst_tri, SeqStep.mid_tri, SeqStep.lst_tri] at h
    rw [add_right_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAC (by positivity))

private theorem squareIdeal_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (f : ℂ[X]) (h₀ : f.coeff 0 = 0) (h₁ : f.coeff 1 = 0) :
    aeval T f ∈ SquareIdeal T := by
  have h : (X : ℂ[X]) ^ 2 ∣ f := X_pow_dvd_iff.mpr <| by
    intro j hj
    interval_cases j <;> assumption
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, KomorebiLp.CoefficientBudget.squareEval_apply T q⟩

private def coordinateConjugation {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (J : V ≃L[ℂ] F) :
    (V →L[ℂ] V) →ₐ[ℂ] (F →L[ℂ] F) where
  toFun U := J.toContinuousLinearMap.comp (U.comp J.symm.toContinuousLinearMap)
  map_one' := by ext x; exact J.apply_symm_apply x
  map_zero' := by ext x; simp
  map_mul' U W := by
    ext x
    change J (U (W (J.symm x))) = J (U (J.symm (J (W (J.symm x)))))
    rw [J.symm_apply_apply]
  map_add' U W := by ext x; exact J.map_add _ _
  commutes' r := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self]

private def gridFrameEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {m : ℕ} {ny : E → ℝ} {ny' : F → ℝ}
    (S : SeqStep p a w E (PiLp p (fun _ : Fin m => E)) F ny ny') :
    PiLp p (fun _ : Fin (m + 2) => E) ≃L[ℂ] F :=
  ((gridSplit m).trans S.equiv.symm).toContinuousLinearEquiv

/-- A signed finite step in weighted coordinates, with both endpoint power
flags and a simultaneous lift of the old order-two polynomial actions. -/
structure WeightedSignedCoupling (p : ℝ≥0∞) [Fact (1 ≤ p)] (a w : ℝ) (d : ℕ)
    (t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d))
    (δ η : ℝ) where
  m : ℕ
  dim : ℕ := d + d + m * d
  dim_eq : dim = d + d + m * d
  G' : FinLp p (Fin dim) ≃L[ℂ] FinLp p (Fin dim)
  S : SeqStep p a w (FinLp p (Fin d)) (PiLp p (fun _ : Fin m => FinLp p (Fin d))) (FinLp p (Fin dim))
    (fun z => ‖G z‖) (fun z => ‖G' z‖)
  initial : ∀ x, S.Jlin x = zeroExt p x
  op : FinLp p (Fin dim) →L[ℂ] FinLp p (Fin dim)
  seed : FinLp p (Fin dim)
  basis : Basis (Fin dim) ℂ (FinLp p (Fin dim))
  basis_eq : ∀ i, basis i = (op ^ i.val) seed
  nilpotent : op ^ dim = 0
  near : ‖op - S.diag t 0 t‖ ≤ δ
  near_aux : ∀ z, ‖G' ((op - S.diag t 0 t) z)‖ ≤ δ * ‖G' z‖
  lift : ((FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) ×
    (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))) →ₗ[ℂ] (FinLp p (Fin dim) →L[ℂ] FinLp p (Fin dim))
  split : ∀ f g : ℂ[X], f.coeff 0 = 0 → f.coeff 1 = 0 → g.coeff 0 = 0 → g.coeff 1 = 0 →
    (∃ h : ℂ[X], h.coeff 0 = 0 ∧ h.coeff 1 = 0 ∧ lift (aeval t f, aeval t g) = aeval op h) ∧
    ‖lift (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
      η * (‖aeval t f‖ + ‖aeval t g‖)
  first : ∀ z, S.fst ((op ^ (d * d)) z) = 0
  last : ∀ v, S.tri 0 0 v ∈ LinearMap.range ((op ^ (2 * (d * d))).toLinearMap)

set_option maxHeartbeats 1200000 in
theorem exists_weighted_signed_coupling (hp : p ≠ ⊤) {d : ℕ} (hd : 0 < d)
    (t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) (ht : ‖t‖ < 1) (e : FinLp p (Fin d))
    (b : Basis (Fin d) ℂ (FinLp p (Fin d))) (hb : ∀ i, b i = (t ^ i.val) e) (hnil : t ^ d = 0)
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Nonempty (WeightedSignedCoupling p a w d t G δ η) := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨C, hC, htransport⟩ := exists_transport_grid_reference hp ha0 ha1 hw G
  let δ₁ := δ / (1 + C)
  let η₁ := η / (1 + C)
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  have hcδ : C * δ₁ ≤ δ := by
    calc
      _ ≤ (1 + C) * δ₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ₁.le
      _ = _ := by dsimp [δ₁]; field_simp
  have hcη : C * η₁ ≤ η := by
    calc
      _ ≤ (1 + C) * η₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη₁.le
      _ = _ := by dsimp [η₁]; field_simp
  obtain ⟨⟨N, hlarge, U, c, hc, hUnil, hU, L, hLmem, hLerr, hfirst, hlast⟩⟩ :=
    exists_zero_middle_step hp t ht e hd b hb hnil hδ₁ hη₁
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨G', S, hS⟩ := exists_grid_coordStep d m ha0 ha1 hw G
    let V := PiLp p (fun _ : Fin (m + 2) => FinLp p (Fin d))
    let F := FinLp p (Fin (d + d + m * d))
    let J : V ≃L[ℂ] F := gridFrameEquiv S
    let Φ := coordinateConjugation J
    let T := Φ U
    let v : V := PiLp.single p (0 : Fin (m + 2)) e
    have hpow (k : ℕ) (x : V) : (T ^ k) (J x) = J ((U ^ k) x) := by
      change (Φ U ^ k) (J x) = _
      rw [← map_pow]
      change J ((U ^ k) (J.symm (J x))) = _
      rw [J.symm_apply_apply]
    have hdim : d + d + m * d = d * (m + 2) := by ring
    let cb := (c.map J.toLinearEquiv).reindex (finCongr hdim.symm)
    have hc' (i : Fin (d + d + m * d)) : cb i = (T ^ i.val) (J v) := by
      rw [hpow]
      simp only [cb, Basis.reindex_apply, Basis.map_apply]
      rw [hc]
      rfl
    have ht' : T ^ (d + d + m * d) = 0 := by
      calc
        _ = T ^ (d * (m + 2)) := congrArg (fun j : ℕ => T ^ j) hdim
        _ = 0 := by change Φ U ^ (d * (m + 2)) = 0; rw [← map_pow, hUnil, map_zero]
    obtain ⟨hnear, hnear_aux⟩ := htransport m G' S t t U
    have hnear' : ‖T - S.diag t 0 t‖ ≤ δ :=
      hnear.trans ((mul_le_mul_of_nonneg_left hU hC.le).trans hcδ)
    have hnear_aux' (z : F) : ‖G' ((T - S.diag t 0 t) z)‖ ≤ δ * ‖G' z‖ :=
      (hnear_aux z).trans <| mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hU hC.le).trans hcδ) (norm_nonneg _)
    let ι := (SquareIdeal t).subtype
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ι (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
    have hπ' (A : SquareIdeal t) : π (ι A) = A := LinearMap.congr_fun hπ A
    let Λ := Φ.toLinearMap.comp (L.comp (π.prodMap π))
    have hΛ (A B : SquareIdeal t) : Λ (A.val, B.val) = Φ (L (A, B)) := by
      change Φ (L (π (ι A), π (ι B))) = _
      rw [hπ' A, hπ' B]
    refine ⟨⟨m, d + d + m * d, rfl, G', S, hS, T, J v, cb, hc', ht', hnear', hnear_aux',
      Λ, ?_, ?_, ?_⟩⟩
    · intro f g hf₀ hf₁ hg₀ hg₁
      let A : SquareIdeal t := ⟨aeval t f, squareIdeal_mem t f hf₀ hf₁⟩
      let B : SquareIdeal t := ⟨aeval t g, squareIdeal_mem t g hg₀ hg₁⟩
      change (∃ h : ℂ[X], h.coeff 0 = 0 ∧ h.coeff 1 = 0 ∧
        Λ (A.val, B.val) = aeval T h) ∧ _
      rw [hΛ]
      refine ⟨?_, ?_⟩
      · obtain ⟨q, hq⟩ := hLmem (A, B)
        have hf := (X_pow_dvd_iff (f := (X : ℂ[X]) ^ 2 * q)).mp ⟨q, rfl⟩
        refine ⟨X ^ 2 * q, hf 0 (by omega), hf 1 (by omega), ?_⟩
        rw [← hq, KomorebiLp.CoefficientBudget.squareEval_apply]
        exact (aeval_algHom_apply Φ U _).symm
      · have h := (htransport m G' S A.val B.val (L (A, B))).1
        exact h.trans (calc
          _ ≤ C * (η₁ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_left (hLerr A B) hC.le
          _ = (C * η₁) * (‖A‖ + ‖B‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcη (by positivity))
    · intro z
      obtain ⟨x, rfl⟩ := J.surjective z
      rw [hpow]
      change (S.equiv (J ((U ^ (d * d)) x))).1 = 0
      rw [show S.equiv (J ((U ^ (d * d)) x)) = gridSplit m ((U ^ (d * d)) x)
        from S.equiv.apply_symm_apply _]
      exact hfirst x
    · intro y
      let target : V := PiLp.single p (Fin.last (m + 1)) y
      obtain ⟨x, hx⟩ := hlast y
      refine ⟨J x, ?_⟩
      change (T ^ (2 * (d * d))) (J x) = S.tri 0 0 y
      rw [hpow, hx]
      apply S.equiv.injective
      change S.equiv (S.equiv.symm (gridSplit m target)) =
        S.equiv (S.equiv.symm (0, 0, y))
      simp only [LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change target 0 = 0
        apply PiLp.single_eq_of_ne
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      · apply WithLp.ofLp_injective p
        funext i
        change target i.castSucc.succ = 0
        apply PiLp.single_eq_of_ne
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      · exact PiLp.single_eq_same (β := fun _ : Fin (m + 2) => FinLp p (Fin d))
          p (Fin.last (m + 1)) y

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_weighted_signed_coupling
