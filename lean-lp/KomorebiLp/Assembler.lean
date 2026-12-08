import KomorebiLp.Statement

/-! Construct the limit and its certificate from estimates on the stage operators. -/

namespace KomorebiLp.Assembler

open Filter
open scoped Topology Polynomial BigOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def coeffCost (p : 𝕜[X]) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * ‖p.coeff j‖

theorem coeffCost_nonneg (p : 𝕜[X]) : 0 ≤ coeffCost p := by
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- All of these estimates refer to the approximating operators. The limit
operator and the witnesses at the limit are constructed by the theorem below. -/
structure StageEstimates (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  op : ℕ → (E →L[𝕜] E)
  d : ℕ → ℕ
  δ : ℕ → ℝ
  rate : ℕ → ℝ
  budget : ℕ → ℝ
  approx : ℕ → E → E
  contractive : ∀ m, ‖op m‖ ≤ 1
  d_pos : ∀ m, 0 < d m
  rate_nonneg : ∀ m, 0 ≤ rate m
  nilpotent : ∀ m, op m ^ d m = 0
  step : ∀ m, ‖op (m + 1) - op m‖ ≤ δ m
  halve : ∀ m, δ (m + 1) ≤ δ m / 2
  fast : ∀ m, 2 * (d m : ℝ) * δ m ≤ rate m ^ d m
  rate_lim : Tendsto rate atTop (𝓝 0)
  budget_lim : Tendsto (fun m => 2 * budget m * δ m) atTop (𝓝 0)
  approx_lim : ∀ x, Tendsto (fun m => approx m x) atTop (𝓝 x)
  stagePairing : ∀ (x : E) (φ : E →L[𝕜] 𝕜), x ≠ 0 → φ ≠ 0 →
    ∃ μ > 0, ∀ᶠ m in atTop, ∃ p : 𝕜[X],
      coeffCost p ≤ budget m ∧ ‖Polynomial.aeval (op m) p‖ ≤ 1 ∧
      μ ≤ RCLike.re (φ ((Polynomial.aeval (op m) p) (approx m x)))

variable [CompleteSpace E] [Nontrivial E]

theorem StageEstimates.exists_limit_certificate (S : StageEstimates 𝕜 E) :
    ∃ T : E →L[𝕜] E, Tendsto S.op atTop (𝓝 T) ∧ Nonempty (TowerCertificate T) := by
  classical
  obtain ⟨T, hTlim, htail⟩ := Decay.geometric_tower_limit S.op S.δ S.step S.halve
  have hT : ‖T‖ ≤ 1 := le_of_tendsto' hTlim.norm S.contractive
  have hw (x : E) (φ : E →L[𝕜] 𝕜) (hx : x ≠ 0) (hφ : φ ≠ 0) :
      Nonempty (Limit.Witness T x φ) := by
    obtain ⟨μ, hμ, hf⟩ := S.stagePairing x φ hx hφ
    let c : ℝ := μ / (2 * (1 + ‖φ‖ * ‖x‖))
    have hc : 0 < c := by dsimp [c]; positivity
    have hb : ∀ᶠ m in atTop, 2 * S.budget m * S.δ m ≤ c := by
      exact (S.budget_lim.eventually_lt_const hc).mono fun _ h => h.le
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hf.and hb)
    have hpair (m : ℕ) := (hm₀ (m + m₀) (by omega)).1
    choose p hp hn hpair using hpair
    refine ⟨{
      v := fun m => S.approx (m + m₀) x
      A := fun m => Polynomial.aeval (S.op (m + m₀)) (p m)
      p := p
      margin := μ
      margin_pos := hμ
      converge := (S.approx_lim x).comp (tendsto_add_atTop_nat m₀)
      norm_A := hn
      pairing := hpair
      eval_error := fun m => ?_ }⟩
    change ‖Polynomial.aeval T (p m) - Polynomial.aeval (S.op (m + m₀)) (p m)‖ ≤ c
    calc
      _ ≤ coeffCost (p m) * ‖T - S.op (m + m₀)‖ :=
        Limit.norm_aeval_sub_le _ _ hT (S.contractive _) _
      _ ≤ S.budget (m + m₀) * (2 * S.δ (m + m₀)) :=
        mul_le_mul (hp m) (htail _) (norm_nonneg _) ((coeffCost_nonneg _).trans (hp m))
      _ = 2 * S.budget (m + m₀) * S.δ (m + m₀) := by ring
      _ ≤ c := (hm₀ _ (by omega)).2
  refine ⟨T, hTlim, ⟨{
    stages := S.op
    dimensions := S.d
    rates := S.rate
    norm_T := hT
    norm_stage := S.contractive
    dim_pos := S.d_pos
    rate_nonneg := S.rate_nonneg
    nilpotent := S.nilpotent
    tail := fun m => ?_
    rates_tendsto := S.rate_lim
    witnesses := hw }⟩⟩
  calc
    _ ≤ (S.d m : ℝ) * (2 * S.δ m) :=
      mul_le_mul_of_nonneg_left (htail m) (Nat.cast_nonneg _)
    _ = 2 * (S.d m : ℝ) * S.δ m := by ring
    _ ≤ _ := S.fast m

theorem StageEstimates.exists_certificate (S : StageEstimates 𝕜 E) :
    ∃ T : E →L[𝕜] E, Nonempty (TowerCertificate T) := by
  obtain ⟨T, _, hT⟩ := S.exists_limit_certificate
  exact ⟨T, hT⟩

end KomorebiLp.Assembler
