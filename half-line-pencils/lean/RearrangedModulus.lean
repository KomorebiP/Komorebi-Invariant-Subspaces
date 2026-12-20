module
public import DistributionLevels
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


theorem InSum.decreasing_nn (hf : InSum f) (t : ℝ) : 0 ≤ decreasing f t := by
  unfold decreasing
  split
  · exact le_csInf (hf.levels_nonempty ‹_›) (fun _ h => h.1)
  exact le_rfl

theorem InSum.decreasing_anti (hf : InSum f) (hs : 0 < s) (hst : s ≤ t) :
    decreasing f t ≤ decreasing f s := by
  rw [decreasing,decreasing,ite_eq_left (hs.trans_le hst),ite_eq_left hs]
  apply csInf_le_csInf (levels_bdd _ _) (hf.levels_nonempty hs)
  exact fun _ h => ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hst)⟩

theorem InSum.lt_decreasing (hf : InSum f) (hs : 0 ≤ s) (ht : 0 < t) :
    s < decreasing f t ↔ ENNReal.ofReal t < massAbove f s := by
  rw [decreasing,ite_eq_left ht]
  constructor
  · intro h
    exact lt_of_not_ge (fun e => h.not_ge (csInf_le (levels_bdd f t) ⟨hs,e⟩))
  intro h
  obtain ⟨r,hr,he⟩ := mass_right f s _ h
  apply hr.trans_le
  apply le_csInf (hf.levels_nonempty ht)
  intro b hb
  exact le_of_not_gt fun h' => he.not_ge ((mass_anti f h'.le).trans hb.2)

theorem InSum.decreasing_meas (hf : InSum f) : Measurable (decreasing f) := by
  apply measurable_of_Ioi
  intro s
  by_cases hs : 0 ≤ s
  · have e : decreasing f ⁻¹' Ioi s =
        Ioi 0 ∩ {u : ℝ | ENNReal.ofReal u < massAbove f s} := by
      ext u
      change s < decreasing f u ↔ 0 < u ∧ _
      by_cases hu : 0 < u
      · simp only [hf.lt_decreasing hs hu,hu,true_and,mem_ofPred_eq]
      simp [decreasing,hu,hs.not_gt]
    rw [e]
    exact measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have e : decreasing f ⁻¹' Ioi s = univ := Set.eq_univ_of_forall fun u =>
    lt_of_lt_of_le (lt_of_not_ge hs) (hf.decreasing_nn u)
  rw [e]
  exact MeasurableSet.univ

theorem InSum.rearranged_mass (hf : InSum f) (hs : 0 ≤ s) :
    volume.restrict (Ioo 0 t) {u | s < decreasing f u} =
      min (ENNReal.ofReal t) (massAbove f s) := by
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hf.decreasing_meas)]
  by_cases h : massAbove f s = ∞
  · have e : {u | s < decreasing f u} ∩ Ioo 0 t = Ioo 0 t := by
      apply inter_eq_self_of_subset_right
      intro u hu
      exact (hf.lt_decreasing hs hu.1).mpr (by rw [h];exact ENNReal.ofReal_lt_top)
    rw [e,Real.volume_Ioo,sub_zero,h,min_eq_left le_top]
  have e : {u | s < decreasing f u} ∩ Ioo 0 t = Ioo 0 (min t (massAbove f s).toReal) := by
    ext u
    change s < decreasing f u ∧ (0 < u ∧ u < t) ↔ 0 < u ∧ u < min t _
    rw [lt_min_iff]
    constructor
    · rintro ⟨k,hu,ht⟩
      exact ⟨hu,ht,(ENNReal.ofReal_lt_iff_lt_toReal hu.le h).mp ((hf.lt_decreasing hs hu).mp k)⟩
    rintro ⟨hu,ht,hb⟩
    exact ⟨(hf.lt_decreasing hs hu).mpr ((ENNReal.ofReal_lt_iff_lt_toReal hu.le h).mpr hb),hu,ht⟩
  rw [e,Real.volume_Ioo,sub_zero,ENNReal.ofReal_min,ENNReal.ofReal_toReal h]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
