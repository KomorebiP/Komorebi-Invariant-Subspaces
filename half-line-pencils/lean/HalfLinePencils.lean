module
public import ScaleTheorem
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

open Realization

variable {S : Duo} {e g : Core} {μ : ℂ → ℕ} {K : ℕ} {c : ℕ → ℂ} {req : Requests} {b : Gauge.Family}

theorem common_membership [CompleteSpace E] [CompleteSpace F] [Nontrivial E] [Nontrivial F]
    (hs : BuiltPair S.A S.B) {f : Functions X} {k : Functions Y}
    {φ : E →L[ℂ] ℂ} {ψ : F →L[ℂ] ℂ} (h : OnScale S e g μ K c req b f φ)
    (l : OnScale S e g μ K c req b k ψ) {x : E} {y : F}
    (eq : f.val x =ᵐ[half] k.val y) {w : ℕ → ℂ} (hw : ∀ n, w n ≠ 0) (I : Set ℕ) :
    x ∈ cutSpace (fun n => φ.comp (resolvent (X.lift S) (w n))) I ↔
    y ∈ cutSpace (fun n => ψ.comp (resolvent (Y.lift S) (w n))) I := by
  have same (n) : (φ.comp (resolvent (X.lift S) (w n))) x =
      (ψ.comp (resolvent (Y.lift S) (w n))) y := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.read,l.read]
    exact DFunLike.congr_fun ((f.agree k _ _).mp (common_resolvents (S := S) hs f k eq (hw n))) g
  exact ⟨fun a n hn => (same n).symm.trans (a n hn),fun a n hn => (same n).trans (a n hn)⟩

universe u₁

/-- Measurable input factors in bounded integrable representatives.
No second space, test family, orbit estimates or operator are inputs. -/
theorem half_line_pencils {e g : ℝ → ℂ} (ie : Integrable e volume) (ig : Integrable g volume)
    (be : ∀ t, ‖e t‖ ≤ M) (bg : ∀ t, ‖g t‖ ≤ C)
    (he : ¬ e =ᵐ[half] 0) (hg : ¬ g =ᵐ[half] 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ)
    (hc : c 0 = ∫ t, e t * g t ∂half) (req : Requests) (b : Gauge.Family) :
    let u := ofFunction ie be
    let v := ofFunction ig bg
    ∃ S : Duo, Simultaneous S u v μ K c req b ∧
      Endpoints S u v μ K c req b ∧
      let Z := rootsAt (det S.A (vec u) (form v))
      Clusters Z req ∧ Gauge.Conclusion Z b ∧
      ∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        [Nontrivial E] {X : Exact E} (f : Functions X), ∃ φ, OnScale S u v μ K c req b f φ ∧
          f.val (X.inc u) =ᵐ[half] e ∧
          (∀ x, φ x = ∫ t, f.val x t * g t ∂half) := by
  intro u v
  have hc' : c 0 = form v (vec u) := by
    rw [hc]
    change _ = ∫ t, g t * vec u t ∂half
    apply integral_congr_ae
    filter_upwards [vec_function ie be] with t ht
    change vec u t = e t at ht
    rw [ht,mul_comm]
  obtain ⟨S,s,t,q,h,z⟩ := scale_theorem.{u₁} u v (nonzero_vector ie be he)
    (nonzero_form ig bg hg) hm K c hc' req b
  refine ⟨S,s,t,q,h,?_⟩
  intro E _ _ _ _ X f
  obtain ⟨φ,hφ⟩ := z f
  refine ⟨φ,hφ,(f.inc u).trans (vec_function ie be),fun x => ?_⟩
  rw [hφ.integral.eval]
  apply integral_congr_ae
  filter_upwards [(f.inc v).trans (vec_function ig bg)] with t ht
  rw [ht]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
