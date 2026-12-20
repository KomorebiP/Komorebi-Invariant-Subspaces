module
public import OptimalDecomposition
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


theorem InSum.integral_decreasing (hf : InSum f) (ht : 0 < t) :
    IntegrableOn (decreasing f) (Ioo 0 t) volume ∧
    (∫ u in Ioo 0 t, decreasing f u) = prefixArea f t := by
  have h : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] decreasing f :=
    Eventually.of_forall hf.decreasing_nn
  refine ⟨⟨hf.decreasing_meas.aestronglyMeasurable,?_⟩,
    integral_eq_lintegral_of_nonneg_ae h hf.decreasing_meas.aestronglyMeasurable⟩
  apply hasFiniteIntegral_iff_enorm.mpr
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (hf.area_finite ht)
  exact Eventually.of_forall fun u => Real.enorm_of_nonneg (hf.decreasing_nn u)

theorem Reads.cost {z : Probe} (h : Reads z f) (hf : InSum f)
    {a : OneSpace} {φ : Row} (e : z = fromOne a + fromRow φ) (ht : 0 < t) :
    prefixArea f t ≤ ‖a‖ + t * ‖φ‖ := by
  have k := (h.decompose hf a (infinityDual.symm φ)).mp
    (by rwa [infinityDual.apply_symm_apply])
  simpa only [LinearIsometryEquiv.norm_map] using cost_lower k ht

theorem Reads.minimum {z : Probe} (h : Reads z f) (hf : InSum f) (ht : 0 < t) :
    ∃ (a : OneSpace) (φ : Row), z = fromOne a + fromRow φ ∧
      ‖a‖ + t * ‖φ‖ = prefixArea f t := by
  obtain ⟨a,b,e,k⟩ := hf.attained ht
  exact ⟨_,_,(h.decompose hf a b).mpr e,by rwa [LinearIsometryEquiv.norm_map]⟩

theorem kBelow_iff {z x : Probe} (hz : Reads z g) (hx : Reads x f)
    (hg : InSum g) (hf : InSum f) (hc : 0 ≤ C) :
    KBelow z x C ↔ ∀ t : ℝ, 0 < t →
      (∫ u in Ioo 0 t, decreasing g u) ≤ C * (∫ u in Ioo 0 t, decreasing f u) := by
  constructor
  · intro h t ht
    rw [(hg.integral_decreasing ht).2,(hf.integral_decreasing ht).2]
    obtain ⟨a,φ,e,k⟩ := hx.minimum hf ht
    by_contra! hn
    let ε := (prefixArea g t - C * prefixArea f t) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hn)
    obtain ⟨b,ψ,u,v⟩ := h t ht a φ e ε hε
    rw [k] at v
    have l := (hz.cost hg u ht).trans v
    unfold ε at l
    linarith
  intro h t ht a φ e ε hε
  obtain ⟨b,ψ,u,v⟩ := hz.minimum hg ht
  have he := h t ht
  rw [(hg.integral_decreasing ht).2,(hf.integral_decreasing ht).2] at he
  exact ⟨b,ψ,u,v.trans_le (he.trans ((mul_le_mul_of_nonneg_left (hx.cost hf e ht) hc).trans
    (le_add_of_nonneg_right hε.le)))⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
