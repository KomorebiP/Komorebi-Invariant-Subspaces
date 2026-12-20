module
public import EndpointPencils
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

def CutsAt (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ) (w : ℕ → ℂ) : Prop :=
    let B := A + s • φ.smulRight x
    let M := cutSpace (fun n => φ.comp (resolvent A (w n)))
    (∀ I J, M I ≤ M J ↔ I ⊆ J) ∧
    ∀ I : Set ℕ, IsClosed (M I : Set E) ∧
      (∀ C : Op E, Commute C B → ∀ y ∈ M I, C y ∈ M I) ∧
      (∃ u : I → M I, LinearIndependent ℂ u) ∧
      LinearIndependent ℂ (fun i : ↥(Iᶜ : Set ℕ) => (M I).mkQ (resolvent A (w i.val) x))

theorem OnScale.cuts [CompleteSpace E] [Nontrivial E] {f : Functions X} {φ : E →L[ℂ] ℂ}
    (h : OnScale S e g μ K c req b f φ) {s : ℂ} {w : ℕ → ℂ} (inj : Function.Injective w)
    (ok : ∀ n, w n ∈ rootsAt (det S.A (vec e) (form g)) s) :
    CutsAt (X.lift S) (X.inc e) φ s w :=
  fixed_cuts h.data.quasi w inj (fun n => h.common _ (ok n))

universe u₁

/-- Simultaneous half-line prescription. The determinant, regular roots,
subsequences and indices for the cuts are chosen independently of the
function space. All integral tests on a space are constructed internally. -/
theorem scale_theorem (e g : Core) (he : vec e ≠ 0) (hg : form g ≠ 0)
    (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = form g (vec e))
    (req : Requests) (b : Gauge.Family) :
    ∃ S : Duo, Simultaneous S e g μ K c req b ∧ Endpoints S e g μ K c req b ∧
      let Z := rootsAt (det S.A (vec e) (form g))
      Clusters Z req ∧ Gauge.Conclusion Z b ∧
      ∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        [Nontrivial E] {X : Exact E} (f : Functions X), ∃ φ, OnScale S e g μ K c req b f φ := by
  obtain ⟨S,s⟩ := prescribe_all e g he hg hm K c hc req b
  obtain ⟨t,u⟩ := Gauge.separate (root_counts s.scalar.clusters)
  exact ⟨S,s,s.endpoints hm,t,Gauge.consequence u,fun f => s.on_scale hm f⟩

theorem shared_indices {G : ℂ → ℂ} (h : Gauge.Conclusion (rootsAt G) b)
    {s : ℂ} (hs : s ≠ 0) (hn : s ≠ 1) :
    ∃ w : ℕ → ℂ, Function.Injective w ∧ ∀ n, w n ∈ rootsAt G s := by
  let e := (Gauge.infinitely_many h hs hn).natEmbedding _
  exact ⟨fun n => (e n).val,fun _ _ he => e.injective (Subtype.ext he),fun n => (e n).property⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
