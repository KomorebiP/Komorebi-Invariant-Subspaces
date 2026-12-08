import KomorebiLp.DyadicStages
import KomorebiLp.DenseApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Density of the growing dyadic stages in the concrete Lebesgue space. -/

namespace KomorebiLp.DyadicDense

open MeasureTheory Set Filter DyadicStages
open scoped ENNReal BigOperators Topology

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def samples (n R : ℕ) (f : ℝ → 𝕜) : HalfLineLp 𝕜 p :=
  ∑ i : Fin (R * 2 ^ n), indicator n i (f ((i : ℕ) / (2 : ℝ) ^ n))

omit [Fact (1 ≤ p)] in
theorem samples_mem {n R d : ℕ} (hd : R * 2 ^ n ≤ d) (f : ℝ → 𝕜) :
    samples (p := p) n R f ∈ stage 𝕜 p n d := by
  apply (stage 𝕜 p n d).sum_mem
  intro i _
  exact indicator_mem_stage (i.isLt.trans_le hd) _

omit [Fact (1 ≤ p)] in
theorem samples_coe (n R : ℕ) (f : ℝ → 𝕜) :
    ⇑(samples (p := p) n R f) =ᵐ[StepSpace.halfMeasure]
      fun x => ∑ i : Fin (R * 2 ^ n),
        (Dyadic.cell n i).indicator (fun _ => f ((i : ℕ) / (2 : ℝ) ^ n)) x :=
  StepSpace.coe_step _ _ _ _

private theorem point_close (n R : ℕ) {x : ℝ} (hx : 0 ≤ x) (hR : x < R) :
    ∃ i : Fin (R * 2 ^ n), x ∈ Dyadic.cell n i ∧
      dist x ((i : ℕ) / (2 : ℝ) ^ n) < 1 / (2 : ℝ) ^ n := by
  let D : ℝ := 2 ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  let j := ⌊D * x⌋₊
  have hj : j < R * 2 ^ n := by
    apply (Nat.floor_lt (mul_nonneg hD.le hx)).mpr
    push_cast
    change D * x < (R : ℝ) * D
    rwa [mul_comm D x, mul_lt_mul_iff_of_pos_right hD]
  have hlo : (j : ℝ) / D ≤ x := by
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hD.le hx)
  have hhi : x < ((j : ℝ) + 1) / D := by
    apply (lt_div_iff₀ hD).mpr
    rw [mul_comm]
    exact Nat.lt_floor_add_one _
  refine ⟨⟨j, hj⟩, ⟨hlo, hhi⟩, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  change x - (j : ℝ) / D < 1 / D
  rw [add_div] at hhi
  linarith

private theorem finiteWindow (R : ℕ) :
    StepSpace.halfMeasure (Ico (0 : ℝ) R) = (R : ℝ≥0∞) := by
  have he : Ico (0 : ℝ) R ∩ Ioi 0 = Ico (0 : ℝ) R \ {0} := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, Set.mem_sdiff, mem_singleton_iff, mem_Ico]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨hx, hp.ne'⟩
    · rintro ⟨hx, hne⟩
      exact ⟨hx, lt_of_le_of_ne hx.1 (Ne.symm hne)⟩
  rw [StepSpace.halfMeasure, Measure.restrict_apply measurableSet_Ico, he,
    measure_sdiff_null (measure_singleton (0 : ℝ)), Real.volume_Ico, sub_zero,
    ENNReal.ofReal_natCast]

theorem samples_approximate (hp : p ≠ ⊤) (f : ℝ → 𝕜) (R : ℕ)
    (hR : ∀ x : ℝ, (R : ℝ) ≤ x → f x = 0)
    (hf : UniformContinuous f) (hfLp : MemLp f p StepSpace.halfMeasure) :
    Tendsto (fun n => samples (p := p) n R f) atTop (𝓝 (hfLp.toLp f)) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := (R : ℝ) ^ (1 / p.toReal)
  have hC : 0 ≤ C := by positivity
  let η := ε / (2 * (1 + C))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp hf η hη
  have hmesh : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmesh.eventually_lt_const hδ)
  refine ⟨N, fun n hn => ?_⟩
  let I := Ico (0 : ℝ) (R : ℝ)
  have hI : MeasurableSet I := measurableSet_Ico
  have hfinite : StepSpace.halfMeasure I ≠ ⊤ := (finiteWindow R).trans_ne (by finiteness)
  let g : Lp ℝ p StepSpace.halfMeasure := indicatorConstLp p hI hfinite η
  have heg : ‖g‖ = η * C := by
    have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    rw [show g = indicatorConstLp p hI hfinite η by rfl, norm_indicatorConstLp hp₀ hp]
    rw [Real.norm_eq_abs, abs_of_pos hη]
    simp [measureReal_def, show StepSpace.halfMeasure I = (R : ℝ≥0∞) from finiteWindow R, C]
  let err := samples (p := p) n R f - hfLp.toLp f
  have hb : ∀ᵐ x ∂StepSpace.halfMeasure, ‖err x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))),
      samples_coe (p := p) n R f, hfLp.coeFn_toLp,
      Lp.coeFn_sub (samples n R f) (hfLp.toLp f),
      indicatorConstLp_coeFn (c := η) (hs := hI) (hμs := hfinite) (p := p)]
      with x hx hs hfEval he hg
    change 0 < x at hx
    change ‖(samples (p := p) n R f - hfLp.toLp f) x‖ ≤ g x
    rw [he, Pi.sub_apply, hs, hfEval]
    change _ ≤ (indicatorConstLp p hI hfinite η) x
    rw [hg]
    by_cases hxR : x < R
    · obtain ⟨i, hi, hdist⟩ := point_close n R hx.le hxR
      have heval : (∑ j : Fin (R * 2 ^ n),
          (Dyadic.cell n j).indicator (fun _ => f ((j : ℕ) / (2 : ℝ) ^ n)) x) =
          f ((i : ℕ) / (2 : ℝ) ^ n) := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
          have hno : x ∉ Dyadic.cell n j :=
            fun hj => (Set.disjoint_left.mp (Dyadic.cells_disjoint n hne)) hj hi
          simp [hno]
        · simp
      rw [heval, indicator_of_mem (show x ∈ I from ⟨hx.le, hxR⟩), ← dist_eq_norm, dist_comm]
      exact (hunif (hdist.trans (hN n hn))).le
    · have hzero : ∀ j : Fin (R * 2 ^ n), x ∉ Dyadic.cell n j := by
        intro j hj
        have hup : ((j : ℕ) + 1 : ℝ) / (2 : ℝ) ^ n ≤ R := by
          apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
          exact_mod_cast (Nat.succ_le_of_lt j.isLt)
        exact hxR (hj.2.trans_le hup)
      simp [hzero, hR x (le_of_not_gt hxR), show x ∉ I from fun hi => hxR hi.2]
  have heLp : eLpNorm err p StepSpace.halfMeasure ≤ eLpNorm g p StepSpace.halfMeasure :=
    eLpNorm_mono_ae_real (Lp.aestronglyMeasurable err) hb
  have heReal : ‖err‖ ≤ ‖g‖ :=
    ENNReal.toReal_mono (Lp.memLp g).ne heLp
  rw [dist_eq_norm]
  change ‖err‖ < ε
  apply heReal.trans_lt
  rw [heg]
  dsimp [η]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (1 + C))]
  nlinarith

theorem dense_stages (hp : p ≠ ⊤) (d : ℕ → ℕ)
    (cover : ∀ R : ℕ, ∀ᶠ n in atTop, R * 2 ^ n ≤ d n) :
    Dense (↑(⨆ n, stage 𝕜 p n (d n)) : Set (HalfLineLp 𝕜 p)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  let μ := StepSpace.halfMeasure
  have he : ENNReal.ofReal (ε / 3) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  obtain ⟨f, hcompact, hfx, hcont, hf⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le hp he
  let fLp : HalfLineLp 𝕜 p := hf.toLp f
  have hclose : dist x fLp ≤ ε / 3 := by
    rw [Lp.dist_def]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have hAE : (⇑x - ⇑fLp : ℝ → 𝕜) =ᵐ[μ] (⇑x - f) := by
      filter_upwards [hf.coeFn_toLp] with y hy
      change x y - (hf.toLp f) y = x y - f y
      rw [hy]
    rw [eLpNorm_congr_ae hAE]
    exact hfx
  obtain ⟨B, hB⟩ := hcompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R, hR⟩ := exists_nat_gt B
  have hout (y : ℝ) (hy : (R : ℝ) ≤ y) : f y = 0 := by
    by_contra hn
    have hm : y ∈ tsupport f := subset_tsupport _ (show y ∈ Function.support f from hn)
    have hb : dist y (0 : ℝ) ≤ B := hB hm
    rw [Real.dist_0_eq_abs, abs_of_nonneg ((Nat.cast_nonneg R).trans hy)] at hb
    exact hR.not_ge (hy.trans hb)
  have happrox : ∀ᶠ n : ℕ in atTop, dist (samples (p := p) n R f) fLp < ε / 3 := by
    exact Metric.tendsto_nhds.mp (samples_approximate hp f R hout
      (hcompact.uniformContinuous_of_continuous hcont) hf) _ (by positivity)
  obtain ⟨n, hn, hcov⟩ := (happrox.and (cover R)).exists
  refine ⟨samples n R f, Metric.mem_ball.mpr ?_,
    (le_iSup (fun m => stage 𝕜 p m (d m)) n) (samples_mem hcov f)⟩
  rw [dist_comm x fLp] at hclose
  exact (dist_triangle _ fLp x).trans_lt (by linarith)

theorem coverage_of_growth (d : ℕ → ℕ) (h0 : 0 < d 0)
    (hgrow : ∀ n, 3 * d n ≤ d (n + 1)) (R : ℕ) :
    ∀ᶠ n in atTop, R * 2 ^ n ≤ d n := by
  have hexists (k : ℕ) : ∃ n, (k + 1) * 2 ^ n ≤ d n := by
    induction k with
    | zero => exact ⟨0, by simpa using Nat.succ_le_of_lt h0⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 2, ?_⟩
      calc
        _ = ((k + 1 + 1) * 4) * 2 ^ n := by rw [pow_add]; norm_num; ring
        _ ≤ (9 * (k + 1)) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * (3 * ((k + 1) * 2 ^ n)) := by ring
        _ ≤ 3 * (3 * d n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)
        _ ≤ 3 * d (n + 1) := Nat.mul_le_mul_left _ (hgrow n)
        _ ≤ d (n + 2) := hgrow (n + 1)
  obtain ⟨m, hm⟩ := hexists R
  apply eventually_atTop.mpr
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ R)).trans hm
  | succ k ih =>
    change R * 2 ^ ((m + k) + 1) ≤ d ((m + k) + 1)
    rw [pow_succ, ← mul_assoc, mul_comm _ 2]
    exact ((Nat.mul_le_mul_left _ ih).trans (by omega : 2 * d (m + k) ≤ 3 * d (m + k))).trans
      (hgrow (m + k))

theorem dense_growing_stages (hp : p ≠ ⊤) (d : ℕ → ℕ) (h0 : 0 < d 0)
    (hgrow : ∀ n, 3 * d n ≤ d (n + 1)) :
    Dense (↑(⨆ n, stage 𝕜 p n (d n)) : Set (HalfLineLp 𝕜 p)) :=
  dense_stages hp d (coverage_of_growth d h0 hgrow)

end KomorebiLp.DyadicDense
