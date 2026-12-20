module
public import FullSymmetry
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
open scoped ENNReal ComplexConjugate


open Set
variable {f g : ℝ → ℂ} {t c s : ℝ}


theorem InSum.prefix_lower (hf : InSum f) (ht : 0 < t) :
    t * decreasing f t ≤ prefixArea f t := by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ prefixArea f t from ENNReal.toReal_nonneg),
    prefixArea,ENNReal.ofReal_toReal (hf.area_finite ht).ne,hf.area_at ht,ENNReal.ofReal_mul ht.le]
  exact le_add_right le_rfl

theorem InSum.bounded_of_prefix (hf : InSum f) (hc : 0 ≤ c)
    (h : ∀ t, 0 < t → prefixArea f t ≤ t * c) : ∀ᵐ u ∂half, ‖f u‖ ≤ c := by
  have m : massAbove f c = 0 := by
    by_contra! he
    obtain ⟨t,_,hp,ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_of_ne_zero he)
    have ht' := ENNReal.ofReal_pos.mp hp
    have h' := (hf.lt_decreasing hc ht').mpr ht
    exact (mul_lt_mul_of_pos_left h' ht').not_ge ((hf.prefix_lower ht').trans (h _ ht'))
  rw [ae_iff]
  simp only [not_le]
  exact m

theorem bounded_sum (y : InfinitySpace) : InSum (⇑y) := by
  refine ⟨0,y,?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 1 half] with t ht
  rw [ht,Pi.zero_apply,zero_add]

def infinitySpaceModel : FullySymmetric InfinitySpace where
  val y := ⇑y
  meas y := (Lp.stronglyMeasurable y).measurable
  inj _ _ h := Lp.ext h
  add := Lp.coeFn_add
  smul := Lp.coeFn_smul
  sum := bounded_sum
  contains a h := ⟨h.toLp _,h.coeFn_toLp⟩
  submajor := by
    intro y f hm hf h
    have b := hf.bounded_of_prefix (norm_nonneg y) (fun t ht => by
      have k := h t ht
      rw [(hf.integral_decreasing ht).2,((bounded_sum y).integral_decreasing ht).2] at k
      have e : ⇑y =ᵐ[half] fun t => (0 : OneSpace) t + y t := by
        filter_upwards [Lp.coeFn_zero ℂ 1 half] with t hu
        rw [hu,Pi.zero_apply,zero_add]
      simpa using k.trans (cost_lower e ht))
    let k := memLp_top_of_bound hm.aestronglyMeasurable ‖y‖ b
    refine ⟨k.toLp _,k.coeFn_toLp,infinity_bound _ (norm_nonneg y) ?_⟩
    filter_upwards [b,k.coeFn_toLp] with t ht he
    rwa [he]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
