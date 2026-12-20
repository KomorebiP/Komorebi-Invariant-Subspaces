module
public import SmallIntervals
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}

namespace Budget.Cells
open MeasureTheory


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


theorem small_tendsto {f : Functions X} (h : f.OC) :
    Tendsto (fun n => ‖X.inc (smallCore n)‖) atTop (𝓝 0) := by
  have e (n : ℕ) := (f.inc (smallCore n)).trans (small_core_ae n)
  apply h (fun n => X.inc (smallCore n))
  · intro n
    filter_upwards [e n,e (n+1)] with t ht hu
    rw [ht,hu]
    by_cases he : t ∈ smallSet (n+1)
    · have le : rate (n+1) ≤ rate n := by
        rw [rate,rate,pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      have ht' : t ∈ smallSet n := ⟨he.1,he.2.trans le⟩
      simp [smallFn,he,ht']
    simp [smallFn,he]
  filter_upwards [ae_all_iff.mpr e] with t ht
  have lim : Tendsto rate atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply tendsto_const_nhds.congr'
  have u : ∀ᶠ n in atTop, t ∉ smallSet n := by
    by_cases hp : 0 < t
    · filter_upwards [lim.eventually_lt_const hp] with n hn
      exact fun h' => hn.not_ge h'.2
    exact Eventually.of_forall fun n h' => hp h'.1
  filter_upwards [u] with n hn
  rw [ht,smallFn,Set.indicator_of_notMem hn,norm_zero]

theorem Functions.OC.order {f : Functions X} (h : f.OC) {S : Duo} (hS : BuiltPair S.A S.B) :
    OrderContinuous X := by
  obtain ⟨_,_,_,_,r,p,_⟩ := hS
  refine ⟨h.dense,?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := ((small_tendsto h).eventually_lt_const he).exists
  refine ⟨rate n,rate_pos n,?_⟩
  intro a ha hb
  have norm : ‖form (smallCore n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (row_bound (small_bound n))
  have e := below_indicator (smallCore n) a (by rw [small_mass];exact rate_pos n) norm
    (small_self n) (by rw [small_mass];exact hb.le) ha (same_probe r p a)
  rw [← X.core_eq,← X.core_eq] at e
  obtain ⟨z,hz,hle⟩ := X.mono _ _ _ zero_le_one e
  rw [X.inj hz,one_mul] at hle
  exact hle.trans_lt hn

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
