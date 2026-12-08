import KomorebiLp.DyadicMatrixValues
import KomorebiLp.DyadicDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! One common dense core for the intersection of two finite Lebesgue spaces. -/

namespace KomorebiLp.JointDensity

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private noncomputable abbrev μ := StepSpace.halfMeasure

private noncomputable def cutoff (R : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |x|))

private theorem cutoff_one {R x : ℝ} (h : |x| ≤ R) : cutoff R x = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_zero {R x : ℝ} (h : R + 1 ≤ |x|) : cutoff R x = 0 := by
  unfold cutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem cutoff_norm_le (R x : ℝ) : ‖cutoff R x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem compact_approx_ordered (hp : p ≠ ⊤) (hq : q ≠ ⊤) (hpq : p ≤ q)
    (f : ℝ → 𝕜) (hf : MemLp f p μ) (hg : MemLp f q μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : ℝ → 𝕜, Continuous g ∧ HasCompactSupport g ∧ MemLp g p μ ∧ MemLp g q μ ∧
      eLpNorm (f - g) p μ ≤ ε ∧ eLpNorm (f - g) q μ ≤ ε := by
  obtain ⟨δp, hδp, hsplitp⟩ := exists_Lp_half 𝕜 μ p hε.ne'
  obtain ⟨δq, hδq, hsplitq⟩ := exists_Lp_half 𝕜 μ q hε.ne'
  obtain ⟨a, hac, hap, _, ha⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hδp.ne'
  obtain ⟨b, hbc, hbq, _, hb⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hq hδq.ne'
  obtain ⟨Ra, haR⟩ := hac.isBounded.subset_closedBall 0
  obtain ⟨Rb, hbR⟩ := hbc.isBounded.subset_closedBall 0
  let R := max 1 (max Ra Rb)
  let s := Metric.closedBall (0 : ℝ) R
  let t := Metric.closedBall (0 : ℝ) (R + 1)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have ht : MeasurableSet t := Metric.isClosed_closedBall.measurableSet
  have htail {r : ℝ≥0∞} {w : ℝ → 𝕜} {δ : ℝ≥0∞}
      (hw : eLpNorm (f - w) r μ ≤ δ) (hw' : Function.support w ⊆ s) :
      eLpNorm (sᶜ.indicator f) r μ ≤ δ := by
    have he : sᶜ.indicator f = sᶜ.indicator (f - w) := by
      funext x
      by_cases hx : x ∈ s
      · simp [hx]
      · have hz : w x = 0 := Function.notMem_support.mp (fun h => hx (hw' h))
        simp [hx, hz]
    rw [he]
    exact (eLpNorm_indicator_le _ hs.compl).trans hw
  have htailp := htail hap (subset_tsupport _ |>.trans (haR.trans (Metric.closedBall_subset_closedBall
    ((le_max_left Ra Rb).trans (le_max_right 1 _)))))
  have htailq := htail hbq (subset_tsupport _ |>.trans (hbR.trans (Metric.closedBall_subset_closedBall
    ((le_max_right Ra Rb).trans (le_max_right 1 _)))))
  let u := s.indicator f
  have hup : MemLp u p μ := hf.indicator hs
  have huq : MemLp u q μ := hg.indicator hs
  let C : ℝ≥0∞ := 1 + μ t ^ (1 / p.toReal - 1 / q.toReal)
  have hcompact_t : IsCompact t := isCompact_closedBall (0 : ℝ) (R + 1)
  have hfinite : μ t ≠ ∞ := hcompact_t.measure_lt_top.ne
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by
      have hpt : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
      have hqt : 0 < q.toReal := q.toReal_pos_iff_ne_top.mpr hq
      have hle := (ENNReal.toReal_le_toReal hp hq).mpr hpq
      simpa only [one_div] using sub_nonneg.mpr (inv_le_inv₀ hqt hpt |>.mpr hle)) hfinite⟩
  have hC₀ : 0 < C := zero_lt_one.trans_le le_self_add
  let δ := min δq (δp / C)
  have hδ : 0 < δ := lt_min hδq (ENNReal.div_pos hδp.ne' hC)
  obtain ⟨v, _, hvdist, hv, hvmem⟩ := huq.exists_hasCompactSupport_eLpNorm_sub_le hq hδ.ne'
  let g (x : ℝ) := cutoff R x • v x
  have hcontinuous : Continuous g := by
    unfold g cutoff
    fun_prop
  have hcompact : HasCompactSupport g := by
    apply HasCompactSupport.intro hcompact_t
    intro x hx
    have h : R + 1 ≤ |x| := by
      exact le_of_lt (by simpa only [t, Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] using hx)
    simp [g, cutoff_zero h]
  have hgs : MemLp g p μ := hcontinuous.memLp_of_hasCompactSupport hcompact
  have hgq : MemLp g q μ := hcontinuous.memLp_of_hasCompactSupport hcompact
  have hmul : u - g = fun x => cutoff R x • (u x - v x) := by
    funext x
    change u x - cutoff R x • v x = _
    rw [smul_sub]
    by_cases hx : x ∈ s
    · have h := cutoff_one (show |x| ≤ R by simpa only [s, Metric.mem_closedBall, Real.dist_0_eq_abs] using hx)
      rw [h, one_smul, one_smul]
    · simp [u, hx]
  have hqerr : eLpNorm (u - g) q μ ≤ δ := by
    have hm := (huq.sub hgq).aestronglyMeasurable
    rw [hmul] at hm
    rw [hmul]
    apply (eLpNorm_mono hm ?_).trans hvdist
    intro x
    exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_le _ _))
  have hsub : t.indicator (u - g) = u - g := by
    rw [indicator_eq_self]
    apply (Function.support_sub _ _).trans
    apply union_subset
    · intro x hx
      have hsx : x ∈ s := by
        by_contra h
        exact hx (by simp [u, h])
      exact Metric.closedBall_subset_closedBall (by linarith : R ≤ R + 1) hsx
    · intro x hx
      by_contra he
      have h : R + 1 ≤ |x| := le_of_lt (by simpa [t, Metric.mem_closedBall, Real.dist_0_eq_abs] using he)
      exact hx (by simp [g, cutoff_zero h])
  have hperr : eLpNorm (u - g) p μ ≤ δp := by
    let : IsFiniteMeasure (μ.restrict t) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hfinite.lt_top⟩
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((hup.sub hgs).aestronglyMeasurable.restrict (s := t))
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict ht, ← eLpNorm_indicator_eq_eLpNorm_restrict ht, hsub,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    apply h.trans
    have hle : μ t ^ (1 / p.toReal - 1 / q.toReal) ≤ C := by
      rw [show C = μ t ^ (1 / p.toReal - 1 / q.toReal) + 1 by simp only [C, add_comm]]
      exact le_self_add
    calc
      _ ≤ δ * C := mul_le_mul' hqerr hle
      _ ≤ (δp / C) * C := mul_le_mul' (min_le_right _ _) le_rfl
      _ = δp := ENNReal.div_mul_cancel hC₀.ne' hC
  have hdecomp : f - g = (u - g) + sᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ s <;> simp [u, hx, sub_eq_add_neg, add_comm]
  refine ⟨g, hcontinuous, hcompact, hgs, hgq, ?_, ?_⟩
  · rw [hdecomp]
    exact (hsplitp _ _ hperr htailp).le
  · rw [hdecomp]
    exact (hsplitq _ _ (hqerr.trans (min_le_left _ _)) htailq).le

theorem compact_approx (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (f : ℝ → 𝕜) (hf : MemLp f p μ) (hg : MemLp f q μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : ℝ → 𝕜, Continuous g ∧ HasCompactSupport g ∧ MemLp g p μ ∧ MemLp g q μ ∧
      eLpNorm (f - g) p μ ≤ ε ∧ eLpNorm (f - g) q μ ≤ ε := by
  rcases le_total p q with h | h
  · exact compact_approx_ordered hp hq h f hf hg hε
  · obtain ⟨g, gc, gk, gq, gp, hq, hp⟩ := compact_approx_ordered hq hp h f hg hf hε
    exact ⟨g, gc, gk, gp, gq, hp, hq⟩

noncomputable def sampleValues (n R d : ℕ) (g : ℝ → 𝕜) (i : Fin d) : 𝕜 :=
  if i.val < R * 2 ^ n then g ((i : ℕ) / (2 : ℝ) ^ n) else 0

omit [Fact (1 ≤ p)] in
theorem render_samples {n R d : ℕ} (hd : R * 2 ^ n ≤ d) (g : ℝ → 𝕜) :
    DyadicMatrixValues.render (p := p) n d (sampleValues n R d g) = DyadicDense.samples n R g := by
  classical
  apply Lp.ext
  filter_upwards [DyadicMatrixValues.render_ae (p := p) n d (sampleValues n R d g),
    DyadicDense.samples_coe (p := p) n R g] with t ht hs
  rw [ht, hs]
  let A := (Finset.univ : Finset (Fin d)).filter fun i => i.val < R * 2 ^ n
  have hzero (i : Fin d) (_ : i ∈ Finset.univ) (hi : i ∉ A) :
      (Dyadic.cell n i).indicator (fun _ => sampleValues n R d g i) t = 0 := by
    have hi' : ¬i.val < R * 2 ^ n := by simpa [A] using hi
    simp [sampleValues, hi']
  rw [← Finset.sum_subset (Finset.subset_univ A) hzero]
  let e : Fin (R * 2 ^ n) ↪ Fin d := Fin.castLEEmb hd
  symm
  apply Finset.sum_bij (fun i _ => e i)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i _ j _ he
    exact e.injective he
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hi'⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [e, sampleValues, i.isLt]

private theorem dist_toLp_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (x : HalfLineLp 𝕜 r) {g : ℝ → 𝕜} (hg : MemLp g r μ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm (⇑x - g) r μ ≤ ENNReal.ofReal ε) :
    dist x (hg.toLp g) ≤ ε := by
  rw [Lp.dist_def]
  apply ENNReal.toReal_le_of_le_ofReal hε
  have he : (⇑x - ⇑(hg.toLp g)) =ᵐ[μ] ⇑x - g :=
    hg.coeFn_toLp.mono fun _ hx => by simp only [Pi.sub_apply, hx]
  rwa [eLpNorm_congr_ae he]

theorem joint_render (hp : p ≠ ⊤) (hq : q ≠ ⊤) (d : ℕ → ℕ)
    (cover : ∀ R : ℕ, ∀ᶠ n in atTop, R * 2 ^ n ≤ d n)
    (x : HalfLineLp 𝕜 p) (y : HalfLineLp 𝕜 q) (hxy : x =ᵐ[μ] y)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ∃ w : Fin (d n) → 𝕜,
      dist (DyadicMatrixValues.render n (d n) w) x < ε ∧
      dist (DyadicMatrixValues.render n (d n) w) y < ε := by
  have hxp := Lp.memLp x
  have hxq : MemLp x q μ := by
    change eLpNorm x q μ < ∞
    rw [eLpNorm_congr_ae hxy]
    exact Lp.memLp y
  obtain ⟨g, gc, gk, gp, gq, hxg, hyg⟩ := compact_approx hp hq x hxp hxq
    (ε := ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hxclose := dist_toLp_le x gp (by positivity : 0 ≤ ε / 3) hxg
  have hyclose : dist y (gq.toLp g) ≤ ε / 3 := by
    apply dist_toLp_le y gq (by positivity : 0 ≤ ε / 3)
    have he : (⇑y - g) =ᵐ[μ] (⇑x - g) :=
      hxy.symm.mono fun _ h => by simp only [Pi.sub_apply, h]
    rw [eLpNorm_congr_ae he]
    exact hyg
  obtain ⟨B, hB⟩ := gk.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R, hR⟩ := exists_nat_gt B
  have hout (t : ℝ) (ht : (R : ℝ) ≤ t) : g t = 0 := by
    by_contra hn
    have h := hB (subset_tsupport _ (show t ∈ Function.support g from hn))
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg ((Nat.cast_nonneg R).trans ht)] at h
    exact hR.not_ge (ht.trans h)
  have hp' := Metric.tendsto_nhds.mp (DyadicDense.samples_approximate hp g R hout
    (gk.uniformContinuous_of_continuous gc) gp) (ε / 3) (by positivity)
  have hq' := Metric.tendsto_nhds.mp (DyadicDense.samples_approximate hq g R hout
    (gk.uniformContinuous_of_continuous gc) gq) (ε / 3) (by positivity)
  obtain ⟨n, hn, hRdn, hnp, hnq⟩ := ((eventually_ge_atTop N).and
    ((cover R).and (hp'.and hq'))).exists
  refine ⟨n, hn, sampleValues n R (d n) g, ?_, ?_⟩
  · rw [render_samples hRdn]
    exact (dist_triangle _ (gp.toLp g) _).trans_lt (by linarith [dist_comm x (gp.toLp g)])
  · rw [render_samples hRdn]
    exact (dist_triangle _ (gq.toLp g) _).trans_lt (by linarith [dist_comm y (gq.toLp g)])

end KomorebiLp.JointDensity
