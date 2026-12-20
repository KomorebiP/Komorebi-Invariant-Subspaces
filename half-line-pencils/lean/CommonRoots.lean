module
public import IntegralAssociate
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

variable {S : Duo}
open scoped ENNReal

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}

open Realization

def rootsAt (G : ℂ → ℂ) (s : ℂ) : Set ℂ :=
  {w | w ≠ 0 ∧ s ≠ 0 ∧ G w⁻¹ = (s-1)/s ∧ deriv G w⁻¹ ≠ 0}

theorem root_counts {G : ℂ → ℂ} {req : Requests} (hc : Scalar.Counts G req) :
    Clusters (rootsAt G) req := by
  intro l
  obtain ⟨j,hj,hit⟩ := hc l
  refine ⟨j,hj,?_⟩
  intro K hk hr
  filter_upwards [hit K hk hr] with n hn
  intro s hs
  obtain ⟨v,hv,h⟩ := hn s hs
  refine ⟨v,hv,fun i => ⟨(h i).1,?_,(hr _ hs).1,(h i).2⟩⟩
  intro z
  exact req.away l (j n) (z ▸ (h i).1)

variable [CompleteSpace E]

theorem common_roots {A : Op E} {x : E} {G : ℂ → ℂ}
    (ha : spectralRadius ℂ A = 0) (hd : det A x φ = G) (hg : Differentiable ℂ G) (s : ℂ) :
    rootsAt G s ⊆ SimpleSet A x φ s :=
  fun _ h => Realization.simple ha hd hg h.1 h.2.1 h.2.2.1 h.2.2.2

omit [CompleteSpace E] in
theorem fixed_cuts {A : Op E} {x : E} {s : ℂ}
    (ha : spectralRadius ℂ A = 0) (w : ℕ → ℂ) (inj : Function.Injective w)
    (ok : ∀ n, w n ∈ SimpleSet A x φ s) :
    let B := A + s • φ.smulRight x
    let M := cutSpace (fun n => φ.comp (resolvent A (w n)))
    (∀ I J, M I ≤ M J ↔ I ⊆ J) ∧
    ∀ I : Set ℕ, IsClosed (M I : Set E) ∧
      (∀ C : Op E, Commute C B → ∀ y ∈ M I, C y ∈ M I) ∧
      (∃ u : I → M I, LinearIndependent ℂ u) ∧
      LinearIndependent ℂ (fun i : ↥(Iᶜ : Set ℕ) => (M I).mkQ (resolvent A (w i.val) x)) := by
  have hw (n : ℕ) := Transform.outside A ha (ok n).1.1
  have root (n : ℕ) : s * φ (resolvent A (w n) x) = 1 := by
    apply (rank_one_spectrum A x φ s (w n) (by simpa [spectrum] using hw n)).mp
    obtain ⟨v,hv,eq⟩ := (ok n).1.2
    intro hu
    let K := algebraMap ℂ (Op E) (w n) - (A + s • φ.smulRight x)
    have hk : IsUnit K := hu
    have hz : K v = 0 := sub_eq_zero.mpr eq.symm
    have z : ((↑(hk.unit⁻¹) : Op E) * K) v = 0 := by rw [mul_apply_eq_comp,hz,map_zero]
    rw [hk.val_inv_mul] at z
    exact hv z
  exact spectral_cuts A x φ s w inj (fun n => resolvent A (w n))
    (fun n y => (resolvent_actions A (hw n) y).1)
    (fun n y => (resolvent_actions A (hw n) y).2) root (fun n => (ok n).2.2)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
