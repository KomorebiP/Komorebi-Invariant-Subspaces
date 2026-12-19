import FourPair
import Cells
open KomorebiLp MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder
noncomputable section
open Beyond Set ContinuousLinearMap TopologicalSpace
open Beyond.Rearrange
namespace Paper
set_option maxHeartbeats 1600000

theorem fourth_indicator :
    ‖bar 1 (width 4)‖ = 1/16 ∧ ‖bar 2 (width 4)‖ = 1/4 ∧ ‖bar ∞ (width 4)‖ = 1 := by
  rw [(heights 4).1,(heights 4).2.1,(heights 4).2.2,
    show width 4 = (1/4:ℝ)^2 by norm_num [width],Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

theorem iterates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (A : Op V) (h : spectralRadius ℂ A = 0) (f : V) :
    Tendsto (fun k : ℕ => (A^k) f) atTop (𝓝 0) := by
  have ev := power_upper A (show radius A < 1/2 by norm_num [radius,h])
  have t : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (ev.mono fun _ he => he.le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℂ V f).continuous.tendsto 0).comp t

theorem initial_moment : (∫ t in Ioo (1/2:ℝ) 1, left t ∂μ) = 0 := by
  apply setIntegral_eq_zero_of_ae_eq_zero
  filter_upwards [bar_ae ∞ (1/2)] with t ht he
  exact ht.trans (indicator_of_notMem (fun h : t ∈ Ioo (0:ℝ) (1/2) => not_lt.mpr he.1.le h.2) _)

namespace Four

def tie := tab (1:ℝ) (1/2) (1/2) 0
theorem selection :
    (∫ t, tie t ∂μ) = 1/2 ∧ (∫ t, tie t * ‖f t‖ ∂μ) = H f (1/2) := by
  have h : (fun t => tie t * ‖f t‖) =ᵐ[μ] tab (3:ℝ) 1 1 0 := by
    filter_upwards [f_norm] with t ht
    rw [ht]
    unfold tie tab
    split_ifs <;> norm_num
  rw [integral_congr_ae h,at_half.1,tie,total,total]
  norm_num

theorem matrix (v : Lo) :
    let a := 4 * q₁ v
    let b := 4 * q₂ v
    let c := 4 * q₃ v
    let d := 4 * q₄ v
    lo v = b/4 + c/4 + d/2 ∧ hi v = a/2 + b/4 + c/4 := by
  dsimp only
  rw [(values v).1,(values v).2]
  constructor <;> ring
end Four

theorem margin_identity (m : ℝ) : m/2 - m/8 - m/8 = m/4 := by ring

theorem word_ten {a w : ℝ} (h : 0 < w) :
    a + w/2 < (a + w/2 + (a+w))/2 ∧ (a + w/2 + (a+w))/2 = a + 3*w/4 ∧
    (a + 3*w/4) - (a + w/2) = w/4 := by
  constructor
  · linarith
  · constructor <;> ring

theorem ratio (w v : ℝ) : (w / 4) / (v / 4) = w / v := by
  rw [div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]

end Paper

#print axioms Paper.fourth_indicator
#print axioms Paper.iterates
#print axioms Paper.initial_moment
#print axioms Paper.Four.selection
#print axioms Paper.Four.matrix
#print axioms Paper.margin_identity
#print axioms Paper.word_ten
#print axioms Paper.ratio
