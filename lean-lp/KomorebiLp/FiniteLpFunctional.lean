import KomorebiLp.PositiveStepFunctions
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-! A finite-(p) functional has an integrable density on the bounded step functions.
The norm estimates on the functional can be retained without identifying the entire dual space. -/

namespace KomorebiLp.FiniteLpFunctional

open MeasureTheory Set Filter PositiveLebesgueTower PositiveStepFunctions
open scoped ENNReal Topology Function symmDiff

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def ind (s : Set ℝ) (hs : MeasurableSet s) : Space p :=
  indicatorConstLp p hs (measure_ne_top μ s) 1

omit [Fact (1 ≤ p)] in
private theorem ind_finset_union (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    ind (p := p) (⋃ i ∈ s, f i) (s.measurableSet_biUnion fun i _ => hm i) =
      ∑ i ∈ s, ind (p := p) (f i) (hm i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | insert i s hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hij : Disjoint (f i) (⋃ j ∈ s, f j) := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd fun h => hi (h ▸ hj)
    rw [← ih]
    exact indicatorConstLp_disjoint_union (hm i) (s.measurableSet_biUnion fun j _ => hm j)
      _ _ hij 1

private theorem hasSum_ind (hp : p ≠ ∞) (f : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i => ind (p := p) (f i) (hm i)) (ind (⋃ i, f i) (MeasurableSet.iUnion hm)) := by
  let U (s : Finset ℕ) := ⋃ i ∈ s, f i
  let V := ⋃ i, f i
  have hU (s : Finset ℕ) : MeasurableSet (U s) := s.measurableSet_biUnion fun i _ => hm i
  have hUV (s : Finset ℕ) : U s ⊆ V := iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion f i
  have hmono : Monotone U := fun _ _ hs => iUnion_mono fun _ => iUnion_mono' fun h => ⟨hs h, le_rfl⟩
  have hV : (⋃ s, U s) = V := by
    refine (iUnion_subset hUV).antisymm ?_
    apply iUnion_subset
    intro i x hx
    exact mem_iUnion_of_mem {i} (mem_iUnion_of_mem i (mem_iUnion_of_mem (Finset.mem_singleton_self i) hx))
  have ht : Tendsto (fun s => μ (U s)) atTop (𝓝 (μ V)) := by
    change Tendsto ((⇑μ) ∘ U) atTop (𝓝 (μ V))
    rw [← hV]
    exact tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hdiff : Tendsto (fun s => μ (U s ∆ V)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s => μ V - μ (U s)) atTop (𝓝 0) :=
      (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top μ V) (fun s => measure_mono (hUV s))).mpr ht
    apply hsub.congr
    intro s
    rw [symmDiff_of_le (hUV s), measure_sdiff (hUV s) (hU s).nullMeasurableSet (measure_ne_top μ _)]
  have hv := tendsto_indicatorConstLp_set (p := p) (hs := MeasurableSet.iUnion hm)
    (hμs := measure_ne_top μ V) (ht := hU) (hμt := fun s => measure_ne_top μ (U s))
    (c := (1 : ℂ)) hp hdiff
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ind (p := p) (f i) (hm i)) atTop _
  exact hv.congr (fun s => ind_finset_union f hm hd s)

private noncomputable def dualMeasure (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) : ComplexMeasure ℝ := by
  classical
  refine ⟨fun s => if hs : MeasurableSet s then φ (ind s hs) else 0, ?_, ?_, ?_⟩
  · simp [ind, MeasurableSet.empty]
  · intro s hs
    simp [hs]
  · intro f hm hd
    simpa only [dite_eq_left (hm _), dite_eq_left (MeasurableSet.iUnion hm)] using
      φ.hasSum (hasSum_ind hp f hm hd)

private theorem dualMeasure_measurable (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ)
    (s : Set ℝ) (hs : MeasurableSet s) : dualMeasure hp φ s = φ (ind s hs) := by
  classical
  simp [dualMeasure, hs]

private theorem dualMeasure_ac (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) :
    dualMeasure hp φ ≪ᵥ μ.toENNRealVectorMeasure := by
  intro s hs
  by_cases hms : MeasurableSet s
  · have hnull : μ s = 0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable hms] using hs
    have hz : ind (p := p) s hms = 0 := by
      apply Lp.ext
      have h := ae_iff.mpr (show μ {x | ¬ x ∉ s} = 0 by simpa using hnull)
      filter_upwards [indicatorConstLp_coeFn (p := p) (c := (1 : ℂ)) (hs := hms)
        (hμs := measure_ne_top μ s), Lp.coeFn_zero ℂ p μ, h] with x hx hy hx'
      rw [ind, hx, hy, indicator_of_notMem hx']
      rfl
    rw [dualMeasure_measurable hp φ s hms, hz, map_zero]
  · exact (dualMeasure hp φ).not_measurable hms

/-- On every finite cell, a continuous functional is the integral against an (L^1) density. -/
theorem exists_density_on_indicators (hp : p ≠ ∞) (φ : Space p →L[ℂ] ℂ) :
    ∃ g : Space 1, ∀ s (hs : MeasurableSet s), φ (ind s hs) = ∫ t in s, g t ∂μ := by
  let ν := dualMeasure hp φ
  let g := ν.rnDeriv μ
  have hg := ν.integrable_rnDeriv μ
  have hac := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν μ.toENNRealVectorMeasure).mp
    (dualMeasure_ac hp φ)
  let x := (memLp_one_iff_integrable.mpr hg).toLp g
  refine ⟨x, fun s hs => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg))),
    ← dualMeasure_measurable hp φ s hs]
  change ν s = ∫ t in s, g t ∂μ
  apply Complex.ext
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.re μ hac.1)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.re_eq_complex_re, ← integral_re hg.integrableOn]
    exact h.symm
  · have h := congrArg (fun v : SignedMeasure ℝ => v s)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq ν.im μ hac.2)
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h
    rw [← RCLike.im_eq_complex_im, ← integral_im hg.integrableOn]
    exact h.symm

open PositiveCompanion PositiveMatrixTower PositiveReach in
theorem density_on_render (φ : Space p →L[ℂ] ℂ) (g : Space 1)
    (hg : ∀ s (hs : MeasurableSet s), φ (ind s hs) = ∫ t in s, g t ∂μ)
    (n : ℕ) (x : K (dim n)) : φ (render n x) = pair (weights n) x (values n g) := by
  unfold render StepSpace.step pair
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : indicatorConstLp p (region_measurable n i) (measure_ne_top μ (region n i)) (x i) =
      x i • ind (p := p) (region n i) (region_measurable n i) := by
    simpa only [ind, mul_one] using
      (StepSpace.smul_indicatorConstLp (p := p) (region_measurable n i)
        (measure_ne_top μ (region n i)) (x i) 1).symm
  rw [he, map_smul]
  change x i * φ (ind (region n i) (region_measurable n i)) = _
  rw [hg, values_apply]
  have hw : (weights n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cell_length_pos n i).ne'
  field_simp

end KomorebiLp.FiniteLpFunctional
