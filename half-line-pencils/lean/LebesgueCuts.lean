module
public import LebesgueModel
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

open scoped ENNReal

def windows (f : ℝ → ℂ) (n : ℕ) :=
  Set.Icc (0:ℝ) (n:ℝ) ∩ {t | ‖f t‖ ≤ n}

theorem windows_meas {f : ℝ → ℂ} (h : Measurable f) (n : ℕ) :
    MeasurableSet (windows f n) := measurableSet_Icc.inter (measurableSet_le h.norm measurable_const)

theorem windows_mem (f : ℝ → ℂ) :
    ∀ᵐ t ∂half, ∀ᶠ n in atTop, t ∈ windows f n := by
  filter_upwards [show ∀ᵐ t ∂half, t ∈ Set.Ici (0:ℝ) from ae_restrict_mem measurableSet_Ici] with t ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f t‖)] with n hn he
  exact ⟨⟨ht,hn⟩,he⟩

theorem windows_core {f : ℝ → ℂ} (h : Measurable f) (n : ℕ) :
    ∃ a : Core, vec a =ᵐ[half] (windows f n).indicator f := by
  have ht : volume (windows f n) < ∞ :=
    (measure_mono (show windows f n ⊆ Set.Icc (0:ℝ) (n:ℝ) from fun _ h => h.1)).trans_lt
      (measure_Icc_lt_top (μ := volume) (a := (0:ℝ)) (b := (n:ℝ)))
  have hb (t) : ‖(windows f n).indicator f t‖ ≤ (n:ℝ) := by
    by_cases he : t ∈ windows f n
    · rw [Set.indicator_of_mem he]
      exact he.2
    rw [Set.indicator_of_notMem he,norm_zero]
    positivity
  have hg : Integrable ((windows f n).indicator f) volume := by
    apply (integrable_indicator_iff (windows_meas h n)).mpr
    have e : IntegrableOn (fun _ => (n:ℝ)) (windows f n) volume := integrableOn_const ht.ne
    apply e.mono' h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (windows_meas h n)] with t ht'
    exact ht'.2
  exact ⟨ofFunction hg hb,vec_function hg hb⟩

theorem windows_limit {f g : ℝ → ℂ} (h : Measurable f)
    (k : Integrable (fun t => f t * g t) half) :
    Tendsto (fun n => ∫ t, (windows f n).indicator f t * g t ∂half)
      atTop (𝓝 (∫ t, f t * g t ∂half)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t * g t‖) ?_ k.norm ?_ ?_
  · intro n
    have eq : (fun t => (windows f n).indicator f t * g t) =
        (windows f n).indicator (fun t => f t * g t) := by
      funext t
      by_cases ht : t ∈ windows f n <;> simp [ht]
    rw [eq]
    exact (k.indicator (windows_meas h n)).1
  · intro n
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ windows f n <;> simp [ht]
      positivity
  · filter_upwards [windows_mem f] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    rw [Set.indicator_of_mem hn]

def Functions.window (d : Functions X) (x : E) (n : ℕ) :=
  spatialMask (windows_meas (d.meas x) n)

theorem Functions.truncated (d : Functions X) (x : E) (n : ℕ) :
    ∃ a, X.lift (d.window x n).pair x = X.inc a := by
  obtain ⟨a,ha⟩ := windows_core (d.meas x) n
  exact ⟨a,d.unique ((d.restrict (windows_meas (d.meas x) n) x).trans
    (ha.symm.trans (d.inc a).symm))⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
