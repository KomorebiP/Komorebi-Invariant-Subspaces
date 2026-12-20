module
public import LebesgueOrder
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


open Realization

theorem nonzero_vector {f : ℝ → ℂ} (hf : Integrable f volume) (hb : ∀ t, ‖f t‖ ≤ M)
    (h : ¬ f =ᵐ[half] 0) : vec (ofFunction hf hb) ≠ 0 := by
  intro e
  have he := vec_function hf hb
  rw [e] at he
  exact h (he.symm.trans (Lp.coeFn_zero _ _ _))

theorem nonzero_form {f : ℝ → ℂ} (hf : Integrable f volume) (hb : ∀ t, ‖f t‖ ≤ M)
    (h : ¬ f =ᵐ[half] 0) : form (ofFunction hf hb) ≠ 0 := by
  intro e
  apply h
  refine integral_unique (fun _ _ _ => (show Integrable f half from hf.restrict).integrableOn)
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
  intro a
  have k := DFunLike.congr_fun e (vec a)
  change (∫ t, f t * vec a t ∂half) = 0 at k
  simp only [Pi.zero_apply,mul_zero,integral_zero]
  exact (integral_congr_ae (Eventually.of_forall fun t => mul_comm (vec a t) (f t))).trans k

universe u₁ u₂

/-- The half-line pencil. The two operators on L¹ are chosen before either
Banach function space or any coupling. X and Y are in the K-functional
presentation of fully symmetric spaces. Any integral dual pair works. -/
theorem half_line_theorem {e g : ℝ → ℂ} (ie : Integrable e volume) (ig : Integrable g volume)
    (be : ∀ t, ‖e t‖ ≤ M) (bg : ∀ t, ‖g t‖ ≤ C)
    (he : ¬ e =ᵐ[half] 0) (hg : ¬ g =ᵐ[half] 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ)
    (hc : c 0 = ∫ t, e t * g t ∂half) (req : Requests) (b : Gauge.Family) :
    let u := ofFunction ie be
    let v := ofFunction ig bg
    ∃ S : Duo, Simultaneous S u v μ K c req b ∧
      ∀ {E : Type u₁} {F : Type u₂} [NormedAddCommGroup E] [NormedSpace ℂ E]
        [CompleteSpace E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℂ F]
        [Nontrivial F] {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}
        {f : Functions X} {k : Functions Y} (h : IntegralPair f k B),
      f.val (X.inc u) =ᵐ[half] e ∧ k.val (Y.inc v) =ᵐ[half] g ∧
      (∀ x : E, h.spatial.row v x = ∫ t, f.val x t * g t ∂half) ∧
      Pairing.Adjoint B (X.lift S) (Y.lift S.swap) ∧
      Pairing.Adjoint B (X.lift S.swap) (Y.lift S) ∧
      Pairing.WeakTails B (X.lift S) ∧ Pairing.WeakTails B (X.lift S.swap) ∧
      (f.OC → (NoInvariant (X.lift S) ∧ Pairing.NormTails (X.lift S)) ∧
        (NoInvariant (X.lift S.swap) ∧ Pairing.NormTails (X.lift S.swap))) ∧
      spectralRadius ℂ (X.lift S.swap) = 0 ∧
      det (X.lift S) (X.inc u) (h.spatial.row v) = det S.A (vec u) (form v) ∧
      PencilData (X.lift S) (X.inc u) (h.spatial.row v) μ K c req ∧
      Gauge.Conclusion (SimpleSet (X.lift S) (X.inc u) (h.spatial.row v)) b := by
  intro u v
  have hc' : c 0 = form v (vec u) := by
    rw [hc]
    change _ = ∫ t, g t * vec u t ∂half
    apply integral_congr_ae
    filter_upwards [vec_function ie be] with t ht
    change vec u t = e t at ht
    rw [ht,mul_comm]
  obtain ⟨S,s⟩ := prescribe_all u v (nonzero_vector ie be he) (nonzero_form ig bg hg) hm K c hc' req b
  refine ⟨S,s,?_⟩
  intro E F _ _ _ _ _ _ _ X Y B f k h
  obtain ⟨a,a',w,w',n,t⟩ := s.on_space hm h.spatial
  have gv := (k.inc v).trans (vec_function ig bg)
  refine ⟨(f.inc u).trans (vec_function ie be),gv,?_,a,a',w,w',
    fun h' => n (h'.order (S := S) s.built),t⟩
  intro x
  change B x (Y.inc v) = _
  rw [h.integral]
  apply integral_congr_ae
  filter_upwards [gv] with t ht
  rw [ht]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
