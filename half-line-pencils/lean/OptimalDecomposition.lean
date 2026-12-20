module
public import Clipping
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


/-- The integral of the decreasing rearrangement over (0,t), in real scalars. -/
def prefixArea (f : ℝ → ℂ) (t : ℝ) : ℝ := (area f t).toReal

theorem cost_lower {a : OneSpace} {b : InfinitySpace}
    (e : f =ᵐ[half] fun u => a u + b u) (ht : 0 < t) :
    prefixArea f t ≤ ‖a‖ + t * ‖b‖ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (area_bound e ht)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem InSum.attained (hf : InSum f) (ht : 0 < t) :
    ∃ (a : OneSpace) (b : InfinitySpace), f =ᵐ[half] (fun u => a u + b u) ∧
      ‖a‖ + t * ‖b‖ = prefixArea f t := by
  have h := hf.area_finite ht
  rw [hf.area_at ht] at h
  have fin : tailMass f (decreasing f t) < ∞ :=
    lt_of_le_of_lt (le_add_left le_rfl) h
  obtain ⟨a,b,e,u,v⟩ := clip_decomposition hf.aesm (hf.decreasing_nn t) fin
  refine ⟨a,b,e,le_antisymm ?_ (cost_lower e ht)⟩
  rw [prefixArea,hf.area_at ht,← u,← ENNReal.ofReal_mul ht.le,add_comm (ENNReal.ofReal (t * decreasing f t)),
    ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg ht.le (hf.decreasing_nn t)),
    ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) (mul_nonneg ht.le (hf.decreasing_nn t)))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v ht.le)

theorem InSum.k_formula (hf : InSum f) (ht : 0 < t) :
    prefixArea f t = sInf {r : ℝ | ∃ (a : OneSpace) (b : InfinitySpace),
      f =ᵐ[half] (fun u => a u + b u) ∧ ‖a‖ + t * ‖b‖ = r} := by
  obtain ⟨a,b,e,k⟩ := hf.attained ht
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨a,b,e,k⟩,?_⟩
  rintro _ ⟨v,w,h,rfl⟩
  exact cost_lower h ht

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
