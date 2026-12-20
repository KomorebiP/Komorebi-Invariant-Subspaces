module
public import WeightedHilbert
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


theorem square_product (h v : TwoSpace) :
    Integrable (fun t => conj (h t) * v t) half := by
  apply (L2.integrable_inner h v).congr
  exact Eventually.of_forall fun t => by simp [RCLike.inner_apply,mul_comm]

theorem hilbert_bound {φ : Row} {w h : TwoSpace}
    (e : ∀ v : TwoSpace, φ (timesWeight w v) = ∫ t, conj (h t) * v t ∂half) :
    ∀ᵐ t ∂half, ‖h t‖ ≤ ‖φ‖ * ‖w t‖ := by
  let s := {t | ‖φ‖ * ‖w t‖ < ‖h t‖}
  have hs : MeasurableSet s := measurableSet_lt
    (measurable_const.mul (Lp.stronglyMeasurable w).measurable.norm)
    (Lp.stronglyMeasurable h).measurable.norm
  have hm := (Lp.memLp h).indicator hs
  let v := hm.toLp _
  let d := fun t => (conj (h t) * v t).re - ‖φ‖ * ‖timesWeight w v t‖
  have hi : Integrable d half :=
    (square_product h v).re.sub ((L1.integrable_coeFn (timesWeight w v)).norm.const_mul _)
  have le : (∫ t, d t ∂half) ≤ 0 := by
    have a := (Complex.re_le_norm _).trans (φ.le_opNorm (timesWeight w v))
    rw [e,norm_one_half,← integral_const_mul] at a
    refine (integral_sub (square_product h v).re
      ((L1.integrable_coeFn (timesWeight w v)).norm.const_mul ‖φ‖)).trans_le ?_
    exact sub_nonpos.mpr ((integral_re (square_product h v)).trans_le a)
  have eq : ∀ᵐ t ∂half, d t = if ‖φ‖ * ‖w t‖ < ‖h t‖ then
      (‖h t‖ - ‖φ‖ * ‖w t‖) * ‖h t‖ else 0 := by
    filter_upwards [timesWeight_ae w v,hm.coeFn_toLp] with t hw hv
    change v t = _ at hv
    unfold d
    rw [hw,hv]
    by_cases he : ‖φ‖ * ‖w t‖ < ‖h t‖
    · rw [ite_eq_left he,Set.indicator_of_mem (show t ∈ s from he),norm_mul,
        mul_comm (conj (h t)),Complex.mul_conj,Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_re]
      ring
    rw [ite_eq_right he,Set.indicator_of_notMem (show t ∉ s from he)]
    simp
  have nn : 0 ≤ᵐ[half] d := by
    filter_upwards [eq] with t ht
    rw [ht]
    change (0 : ℝ) ≤ _
    split
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt ‹_›)) (norm_nonneg _)
    · exact le_rfl
  have z := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp (le.antisymm (integral_nonneg_of_ae nn))
  filter_upwards [z,eq] with t hz ht
  by_contra! he
  rw [ite_eq_left he] at ht
  have pos := mul_pos (sub_pos.mpr he) (lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (norm_nonneg _)) he)
  exact pos.ne' (ht.symm.trans hz)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
