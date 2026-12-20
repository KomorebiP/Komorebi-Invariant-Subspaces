module
public import PhysicalSchedule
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


/-- The comparison is now for the actual next model and its own
functional, with the cut and exponent used by this transition. -/
theorem Link.bounds {s : Choice} {o y : Old Ω} (p : Link s o y) :
    let a := (p.c.basis p.hρ).step p.c.m
    let T := model y.P y.U y.l y.p
    let g := doubleRow p.H (chi (p.c.basis p.hρ) (negDet Ω o.u) p.c.m)
    Strict (T - asSeq p.d (repeated a)) s.ξ ∧
    Strict ((amp p.η p.ρ p.d : ℂ)⁻¹ • (T^p.d) - asSeq p.d (alternating p.H a)) s.ξ ∧
    Summable (fun i => ‖y.ψ (atom i) - coeffs p.d g i‖) ∧
      (∑' i, ‖y.ψ (atom i) - coeffs p.d g i‖) < s.ξ := by
  intro a T g
  have ht : T = asSeq p.d p.step.S := by
    exact (congrArg (fun z : Old Ω => model z.P z.U z.l z.p) p.same).trans
      (next_operator p.step p.hC p.hη)
  have e (i) : y.ψ (atom i) = coeffs p.d p.step.transported i :=
    (congrArg (fun z : Old Ω => z.ψ (atom i)) p.same).trans (next_coeff p.step p.hC p.hη i)
  simp only [ht,e]
  exact estimates p.step p.first p.second
    (mul_pos p.hη (pow_pos p.hρ _))

open Placement

/-- All stages have the prescribed moments and the extra nonzero
moment. The same run supplies the charts for every request. -/
theorem physical_run {K : ℕ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (plan : ℕ → Old Ω → Choice) (req : Requests) (b : ℕ → ℂ) :
    ∃ r : Schedule.Run (physicalStages hΩ plan) Ω req (K+3),
      (r.a 0).state.u = Jet.seed Ω b K ∧
      (∀ n, Nonempty (Link (plan n (r.a n).state) (r.a n).state (r.a (n+1)).state)) ∧
      (∀ l, StageSupply r.u r.R Ω (req.U l) (req.q l)) ∧
      ∀ n, let o := (r.a n).state
           let m := fun i => o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i)
           (∀ z : ℂ, HasSum (fun i => z^(i+1)*m i) (1-Ω z * Complex.exp (r.u n z))) ∧
             (∀ i ≤ K, m i = b i) ∧ m (K+1) = 1 := by
  obtain ⟨o,hu,_,_,_⟩ := old_seed hΩ (Jet.seed Ω b K)
  have mark : ((physicalStages hΩ plan).p o).coeff (K+3) ≠ 0 := by
    change o.u.coeff _ ≠ 0
    rw [hu,seed_mark]
    exact one_ne_zero
  obtain ⟨r,eq⟩ := Schedule.construct (physicalStages hΩ plan) hΩ h0 (by omega : 0 < K+3)
    req o trivial mark
  refine ⟨r,by rw [eq,hu],fun n => (r.follows n).link,r.supply,?_⟩
  intro n
  let a := (r.a n).state
  have hjet (i) (hi : i ≤ K+3) : a.u.coeff i = (Jet.seed Ω b K).coeff i := by
    have h := r.jet n i hi
    rw [eq] at h
    exact h.trans (congrArg (fun p : ℂ[X] => p.coeff i) hu)
  have az : a.u.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,hjet 0 (by omega),coeff_zero_eq_eval_zero,seed_zero h0]
  have hs (z : ℂ) :
      HasSum (fun i => z^(i+1) * a.ψ ((mass a.l a.p 0 i:ℂ) • columnVec a.P i))
        (1-Ω z * Complex.exp (a.u.eval z)) := by
    simp_rw [a.coeff]
    convert full_series (negDet_entire hΩ a.u) z using 1
    rw [negDet,negDet,h0,az,Complex.exp_zero]
    ring
  exact ⟨hs,Jet.moments hΩ h0 hjet _ hs⟩

end Block
end Krylov
end TQ.Bands
end
