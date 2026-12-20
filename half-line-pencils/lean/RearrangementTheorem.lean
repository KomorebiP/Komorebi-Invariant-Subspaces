module
public import EndpointIdentities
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


open Realization

def intersection (x : OneSpace) (h : MemLp (⇑x) ∞ half) : Core :=
  ⟨(x,infinityDual (h.toLp _)),(common_iff x _).mpr h.coeFn_toLp.symm⟩

theorem intersection_ne {x : OneSpace} (hx : x ≠ 0) (h : MemLp (⇑x) ∞ half) :
    form (intersection x h) ≠ 0 := by
  intro e
  have y : h.toLp _ = 0 := infinityDual.injective (e.trans (map_zero _).symm)
  have k := h.coeFn_toLp
  rw [y] at k
  exact hx (Lp.ext (k.symm.trans ((Lp.coeFn_zero ℂ ∞ half).trans (Lp.coeFn_zero ℂ 1 half).symm)))

universe u₁

/-- The paper's half-line theorem with the usual submajorization hypothesis.
Both factors are a.e. classes in L¹ ∩ L∞. The moment at zero is determined
by the factors, so only the moments of positive order are supplied. -/
theorem rearrangement_theorem (e g : OneSpace) (be : MemLp (⇑e) ∞ half)
    (bg : MemLp (⇑g) ∞ half) (he : e ≠ 0) (hg : g ≠ 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) (b : Gauge.Family) :
    let u := intersection e be
    let v := intersection g bg
    let m : ℕ → ℂ := fun i => if i = 0 then ∫ t, e t * g t ∂half else c i
    ∃ S : Duo, Simultaneous S u v μ K m req b ∧ Endpoints S u v μ K m req b ∧
      let Z := rootsAt (det S.A e (form v))
      Clusters Z req ∧ Gauge.Conclusion Z b ∧
      ∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        [Nontrivial E] (X : FullySymmetric E), ∃ φ, OnScale S u v μ K m req b X.functions φ ∧
          X.val (X.inclusion u) =ᵐ[half] ⇑e ∧
          (∀ x, φ x = ∫ t, X.val x t * g t ∂half) ∧
          ∀ i, 1 ≤ i → i ≤ K → φ (((X.exactSpace.lift S)^i) (X.inclusion u)) = c i := by
  intro u v m
  have hc : m 0 = form v (vec u) := by
    rw [form_eval]
    change (∫ t, e t * g t ∂half) = ∫ t, g t * e t ∂half
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨S,s,t,q,h,z⟩ := scale_theorem.{u₁} u v he (intersection_ne hg bg) hm K m hc req b
  refine ⟨S,s,t,q,h,?_⟩
  intro E _ _ _ _ X
  obtain ⟨φ,hφ⟩ := z X.functions
  refine ⟨φ,hφ,(X.core_exists u).choose_spec,?_,?_⟩
  · intro x
    rw [hφ.read]
    exact (X.reads x v).trans (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))
  intro i hi hk
  exact (hφ.data.moments i hk).trans (ite_eq_right (show i ≠ 0 by omega))

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
