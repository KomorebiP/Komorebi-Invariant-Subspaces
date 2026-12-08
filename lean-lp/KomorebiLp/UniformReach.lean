import KomorebiLp.CyclicReach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform positive pairings for a finite cyclic block with two endpoint maps. -/

namespace KomorebiLp.UniformReach

open Module Polynomial
open scoped Polynomial

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

theorem positive (T : E →L[𝕜] E) (v : E) (φ : E →L[𝕜] 𝕜) (q : 𝕜[X])
    (h : φ (aeval T (X ^ 2 * q) v) ≠ 0) :
    ∃ r : 𝕜[X], ‖aeval T (X ^ 2 * r)‖ ≤ 1 ∧ 0 < RCLike.re (φ (aeval T (X ^ 2 * r) v)) := by
  let A := aeval T (X ^ 2 * q)
  let u := φ (A v)
  have hu : u ≠ 0 := h
  let phase : 𝕜 := (‖u‖ : 𝕜) / u
  let scale : ℝ := (1 + ‖A‖)⁻¹
  have hs : 0 < scale := inv_pos.mpr (by positivity)
  have hp : ‖phase‖ = 1 := by simp [phase, norm_div, hu]
  let c := (scale : 𝕜) * phase
  have hA : aeval T (X ^ 2 * (c • q)) = c • A := by rw [mul_smul_comm, map_smul]
  refine ⟨c • q, ?_, ?_⟩
  · rw [hA, norm_smul]
    change ‖(scale : 𝕜) * phase‖ * ‖A‖ ≤ 1
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hs, hp, mul_one, inv_mul_eq_div]
    apply (div_le_one₀ (by positivity)).mpr
    linarith
  · rw [hA, smul_apply, map_smul, smul_eq_mul]
    change 0 < RCLike.re (((scale : 𝕜) * ((‖u‖ : 𝕜) / u)) * u)
    rw [mul_assoc, div_mul_cancel₀ _ hu, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    exact mul_pos hs (norm_pos_iff.mpr hu)

theorem on_compact (T : E →L[𝕜] E) (K : Set (E × (E →L[𝕜] 𝕜))) (hK : IsCompact K)
    (hqual : ∀ z ∈ K, ∃ q : 𝕜[X], z.2 (aeval T (X ^ 2 * q) z.1) ≠ 0) :
    ∃ μ > (0 : ℝ), ∀ z ∈ K, ∃ r : 𝕜[X], ‖aeval T (X ^ 2 * r)‖ ≤ 1 ∧
      μ ≤ RCLike.re (z.2 (aeval T (X ^ 2 * r) z.1)) := by
  let U (n : ℕ) : Set (E × (E →L[𝕜] 𝕜)) :=
    {z | ∃ r : 𝕜[X], ‖aeval T (X ^ 2 * r)‖ ≤ 1 ∧
      1 / ((n : ℝ) + 1) < RCLike.re (z.2 (aeval T (X ^ 2 * r) z.1))}
  have hU (n : ℕ) : IsOpen (U n) := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨r, hr, hz⟩
    let V := {w : E × (E →L[𝕜] 𝕜) | 1 / ((n : ℝ) + 1) < RCLike.re (w.2 (aeval T (X ^ 2 * r) w.1))}
    refine ⟨V, fun w hw => ⟨r, hr, hw⟩, ?_, hz⟩
    exact isOpen_lt continuous_const
      (RCLike.continuous_re.comp (continuous_snd.clm_apply ((aeval T (X ^ 2 * r)).continuous.comp continuous_fst)))
  have hCover : K ⊆ ⋃ n, U n := by
    intro z hz
    obtain ⟨q, hq⟩ := hqual z hz
    obtain ⟨r, hr, hpos⟩ := positive T z.1 z.2 q hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨n, r, hr, hn⟩
  have hmono : Monotone U := by
    rintro i j hij z ⟨r, hr, h⟩
    exact ⟨r, hr, (Nat.one_div_le_one_div hij).trans_lt h⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hU hCover hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz => ?_⟩
  obtain ⟨r, hr, h⟩ := hn hz
  exact ⟨r, hr, h.le⟩

/-- Qualitative endpoint separation gives a positive margin on the bounded endpoint tests. -/
theorem endpoint_margin [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] E) {n k : ℕ} (hT : T ^ n = 0) (hk : 2 * k + 1 ≤ n)
    (e : E) (b : Basis (Fin n) 𝕜 E) (hb : ∀ i, b i = (T ^ i.val) e)
    (V : E →L[𝕜] F) (W : G →L[𝕜] E)
    (hV : ∀ v, V ((T ^ k) v) = 0) (hW : ∀ w, (T ^ k) (W w) = 0)
    (B η : ℝ) (hη : 0 < η) :
    ∃ μ > (0 : ℝ), ∀ (v : E) (φ : E →L[𝕜] 𝕜), ‖v‖ ≤ B → ‖φ‖ ≤ B →
      η ≤ ‖V v‖ → η ≤ ‖φ.comp W‖ →
      ∃ r : 𝕜[X], ‖aeval T (X ^ 2 * r)‖ ≤ 1 ∧ μ ≤ RCLike.re (φ (aeval T (X ^ 2 * r) v)) := by
  let U := E →L[𝕜] 𝕜
  let : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  let : ProperSpace U := FiniteDimensional.proper_rclike 𝕜 U
  let K : Set (E × U) := (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B) ∩
    ({z | η ≤ ‖V z.1‖} ∩ {z | η ≤ ‖z.2.comp W‖})
  have hK : IsCompact K := by
    apply ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    refine (isClosed_le continuous_const (V.continuous.comp continuous_fst).norm).inter ?_
    exact isClosed_le continuous_const (continuous_snd.clm_comp_const W).norm
  have hqual (z : E × U) (hz : z ∈ K) : ∃ q : 𝕜[X], z.2 (aeval T (X ^ 2 * q) z.1) ≠ 0 := by
    have hv (v : E) : (T ^ k) v ≠ z.1 := fun he => by
      have h := hz.2.1
      change η ≤ ‖V z.1‖ at h
      rw [← he, hV, norm_zero] at h
      exact hη.not_ge h
    have hφ : ∃ w, z.2 (W w) ≠ 0 := by
      by_contra! h
      have hz' : z.2.comp W = 0 := by ext w; exact h w
      have hh := hz.2.2
      change η ≤ ‖z.2.comp W‖ at hh
      rw [hz', norm_zero] at hh
      exact hη.not_ge hh
    obtain ⟨w, hw⟩ := hφ
    obtain ⟨q, hq⟩ := CyclicReach.reach_kernel T hT e b hb hk z.1 (W w) hv (hW w)
    exact ⟨q, hq ▸ hw⟩
  obtain ⟨μ, hμ, hw⟩ := on_compact T K hK hqual
  exact ⟨μ, hμ, fun v φ hv hφ hv' hφ' =>
    hw (v, φ) ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hv,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hφ⟩, hv', hφ'⟩⟩

end KomorebiLp.UniformReach
