module
public import IntegralPair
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
namespace Functions

def OC (f : Functions X) : Prop :=
  ∀ u : ℕ → E, (∀ n, ∀ᵐ t ∂half, ‖f.val (u (n+1)) t‖ ≤ ‖f.val (u n) t‖) →
    (∀ᵐ t ∂half, Tendsto (fun n => ‖f.val (u n) t‖) atTop (𝓝 0)) →
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0)

theorem sub (f : Functions X) (x y : E) :
    f.val (x-y) =ᵐ[half] fun t => f.val x t - f.val y t := by
  let _ : SigmaFinite half := by unfold half;infer_instance
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (f.finite _)
    (fun s hs ht => (f.finite x s hs ht).sub (f.finite y s hs ht))
  intro s hs ht
  obtain ⟨a,ha⟩ := test_set s hs ht
  have e (z : E) : X.read z a = ∫ t in s, f.val z t ∂half := by
    rw [f.test,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [ha] with t h
    rw [h]
    by_cases he : t ∈ s <;> simp [he]
  simp only [Pi.sub_apply]
  rw [integral_sub (f.finite x s hs ht) (f.finite y s hs ht),← e,← e,← e,map_sub,
    LinearMap.sub_apply]

theorem OC.dense {f : Functions X} (h : f.OC) : DenseRange X.inc := by
  intro x
  let u := fun n => X.lift (f.window x n).pair x
  have e (n) : f.val (x-u n) =ᵐ[half] fun t =>
      f.val x t - (windows (f.val x) n).indicator (f.val x) t := by
    filter_upwards [f.sub x (u n),f.restrict (windows_meas (f.meas x) n) x] with t he ht
    exact he.trans (congrArg (f.val x t - ·) ht)
  have lim : Tendsto (fun n => ‖x-u n‖) atTop (𝓝 0) := by
    apply h (fun n => x-u n)
    · intro n
      filter_upwards [e n,e (n+1)] with t ht hn
      rw [ht,hn]
      by_cases a : t ∈ windows (f.val x) n
      · have b : t ∈ windows (f.val x) (n+1) := by
          have l : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by norm_cast;omega
          exact ⟨⟨a.1.1,a.1.2.trans l⟩,le_trans (show ‖f.val x t‖ ≤ n from a.2) l⟩
        simp [a,b]
      by_cases b : t ∈ windows (f.val x) (n+1) <;> simp [a,b]
    · filter_upwards [ae_all_iff.mpr e,windows_mem (f.val x)] with t he ht
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with n hn
      rw [he n,Set.indicator_of_mem hn,sub_self,norm_zero]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const he).exists
  exact ⟨u n,by obtain ⟨a,ha⟩ := f.truncated x n;exact ⟨a,ha.symm⟩,by rwa [dist_eq_norm]⟩

end Functions
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
