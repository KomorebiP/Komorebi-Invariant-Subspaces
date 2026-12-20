module
public import SumFunctions
public import Mathlib.MeasureTheory.Integral.Layercake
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


def massAbove (f : ℝ → ℂ) (s : ℝ) := half {u | s < ‖f u‖}

def levels (f : ℝ → ℂ) (t : ℝ) :=
  {s : ℝ | 0 ≤ s ∧ massAbove f s ≤ ENNReal.ofReal t}

/-- Decreasing rearrangement of the modulus on the positive real axis. -/
def decreasing (f : ℝ → ℂ) (t : ℝ) :=
  if 0 < t then sInf (levels f t) else 0

theorem mass_anti (f : ℝ → ℂ) : Antitone (massAbove f) :=
  fun _ _ h => measure_mono (fun _ k => lt_of_le_of_lt h k)

theorem levels_bdd (f : ℝ → ℂ) (t : ℝ) : BddBelow (levels f t) := ⟨0,fun _ h => h.1⟩

theorem InSum.levels_nonempty (h : InSum f) (ht : 0 < t) : (levels f t).Nonempty := by
  obtain ⟨a,b,e⟩ := h
  let r := ‖a‖ / t + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r + ‖b‖,by positivity,?_⟩
  have hm : massAbove f (r+‖b‖) ≤ half {x | r ≤ ‖a x‖} := by
    apply measure_mono_ae
    filter_upwards [e,infinity_ae b] with x hx hb
    intro h
    change r + ‖b‖ < ‖f x‖ at h
    rw [hx] at h
    linarith [norm_add_le (a x) (b x)]
  have hi := L1.integrable_coeFn a
  have le := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => norm_nonneg (a x))) hi.norm r
  rw [← norm_one_half] at le
  have k : ‖a‖ ≤ r*t := by
    unfold r
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    linarith
  have h' := le_of_mul_le_mul_left (le.trans k) hr
  exact hm.trans ((ENNReal.toReal_le_toReal (hi.measure_norm_ge_lt_top hr).ne
    ENNReal.ofReal_ne_top).mp (by rw [ENNReal.toReal_ofReal ht.le];exact h'))

theorem mass_right (f : ℝ → ℂ) (s : ℝ) (b : ℝ≥0∞) (h : b < massAbove f s) :
    ∃ r, s < r ∧ b < massAbove f r := by
  let u (n : ℕ) := s + 1 / (n+1 : ℝ)
  let A (n : ℕ) := {x | u n < ‖f x‖}
  have m : Monotone A := by
    intro i j hij x hx
    exact lt_of_le_of_lt (add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (show (i:ℝ)+1 ≤ j+1 by exact_mod_cast Nat.add_le_add_right hij 1)) s) hx
  have e : {x | s < ‖f x‖} = ⋃ n, A n := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      have h' : Tendsto u atTop (𝓝 s) := by
        simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
      exact (h'.eventually_lt_const hx).exists
    rintro ⟨n,hn⟩
    exact lt_trans (show s < u n by unfold u;exact lt_add_of_pos_right _ (by positivity)) hn
  rw [massAbove,e,m.measure_iUnion] at h
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨u n,lt_add_of_pos_right _ (by positivity),hn⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
