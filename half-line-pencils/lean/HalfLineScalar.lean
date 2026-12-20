module
public import LebesgueCyclic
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
open MeasureTheory Placement

theorem canonical {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) :
    ∃ (T : Op OneSpace) (e : OneSpace) (g : ℝ → ℂ) (M : ℝ)
      (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M),
      (e =ᵐ[half] (Set.Ico (0:ℝ) 1).indicator (fun _ => (1:ℂ))) ∧
      (∀ t < 0, g t = 0) ∧ (∫ t in Set.Ico (0:ℝ) 1, g t) = c 0 ∧
      Pairing.Separates dualPair T ∧ spectralRadius ℂ T = 0 ∧
      Scalar.Prescription μ K c req (det T e (functional hg hb)) ∧
      ∀ k, functional hg hb ((T^k) e) =
        Jet.coeffAt (fun z => 1-det T e (functional hg hb) z) (k+1) := by
  obtain ⟨Ω,hΩ,h0,hd⟩ := Divisor.realize hm
  obtain ⟨r,p,g,hzero,hs,_,hinit,hn,_,hg,hl,hb,he,_,hlim,_⟩ := integral_run K hΩ h0 req c
  have zero : (r.a 0).state.o.u.eval 0 = 0 := by rw [hs,seed_zero h0]
  let d := assembled r p zero (fun n => (hn n).1)
  let _ : Nontrivial Space := ⟨atom 0,0,by
    intro h
    have e := DFunLike.congr_fun h 0
    change spike 0 0 = 0 at e
    simp [spike] at e⟩
  obtain ⟨T,φ,D,ht,hφ,ha,hm',hu,hr⟩ := d.realize
  have eq : φ = functional hg hb := tendsto_nhds_unique hφ (row_limit r p hg hb hlim)
  subst φ
  refine ⟨T,start r p,g,_,hg,hb,?_,hl,he,all_tests r p hzero ht,ha,?_⟩
  · exact (in_one r p (startStep r p)).coeFn_toL1.trans
      (Eventually.of_forall fun t => congrFun (hinit 0) t)
  · apply Reduction.scalar hd hΩ h0 D ha
    · intro i hi
      apply fixed_moment D
      rw [hm']
      exact Eventually.of_forall fun n => (hn n).2.1 i hi
    · apply fixed_moment D
      rw [hm']
      exact Eventually.of_forall fun n => (hn n).2.2
    · intro i
      rw [hu,hr]
      exact r.supply i

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
