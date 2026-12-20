module
public import LaterErrors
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


namespace Budget
open Placement

/-- The error from all later transitions costs at most a quarter
of the scaled payoff for a fixed matching bound at late levels. -/
theorem quarter {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)
    {J : ℝ} (hJ : 0 ≤ J) :
    ∀ᶠ n in atTop, J * (∑' k, θ (r.a (n+1+k)).state (n+1+k)) ≤
      (1/2:ℝ)^(n+1) * (p n).μ / 4 := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul J
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ) < 64)] with n hn
  refine (mul_le_mul_of_nonneg_left (later_error r p n).2 hJ).trans ?_
  have e : J*(1/2:ℝ)^(n+1) ≤ 32 := by rw [pow_succ];linarith
  have h := mul_le_mul_of_nonneg_right e
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n+1)) (p n).positive.le)
  rw [show (1/4:ℝ)^(n+1) = (1/2:ℝ)^(n+1)*(1/2:ℝ)^(n+1) by
    rw [← mul_pow];norm_num]
  linarith

/-- Analytic scheduling and the adaptive finite constraints hold on
the same run. The state includes all old tests and sparse exponents. -/
theorem adaptive_run {K : ℕ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (req : Requests) (b : ℕ → ℂ) :
    ∃ r : Schedule.Run (stages hΩ) Ω req (K+3),
      (r.a 0).state.o.u = Jet.seed Ω b K ∧
      (r.a 0).state.threshold = 3 ∧
      (∀ n, Nonempty (Visit n (r.a n).state (r.a (n+1)).state)) ∧
      (∀ l, StageSupply r.u r.R Ω (req.U l) (req.q l)) ∧
      ∀ n, let o := (r.a n).state.o
           let m := fun i => o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i)
           (∀ z : ℂ, HasSum (fun i => z^(i+1)*m i) (1-Ω z * Complex.exp (r.u n z))) ∧
             (∀ i ≤ K, m i = b i) ∧ m (K+1) = 1 := by
  obtain ⟨o,hu,_,_,_⟩ := old_seed hΩ (Jet.seed Ω b K)
  have mark : ((stages hΩ).p (seedState o)).coeff (K+3) ≠ 0 := by
    change o.u.coeff _ ≠ 0
    rw [hu,seed_mark]
    exact one_ne_zero
  obtain ⟨r,eq⟩ := Schedule.construct (stages hΩ) hΩ h0 (by omega : 0 < K+3)
    req (seedState o) trivial mark
  refine ⟨r,by rw [eq];exact hu,by rw [eq];rfl,fun n => (r.follows n).link,r.supply,?_⟩
  intro n
  let a := (r.a n).state.o
  have hjet (i) (hi : i ≤ K+3) : a.u.coeff i = (Jet.seed Ω b K).coeff i := by
    have h := r.jet n i hi
    rw [eq] at h
    exact Eq.trans (show a.u.coeff i = o.u.coeff i from h) (congrArg (fun p : ℂ[X] => p.coeff i) hu)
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

end Budget

end Block
end Krylov
end TQ.Bands
end
