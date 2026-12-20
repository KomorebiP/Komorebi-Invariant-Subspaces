module
public import NonzeroDensity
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

/-- The same run gives every requested analytic chart, the prescribed moments,
a common initial vector and a nonzero limit row on the half-line. The
operators appearing here are still the finite, cell-averaged maps. -/
theorem integral_run (K : ℕ) (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (req : Requests) (b : ℕ → ℂ) :
    ∃ (r : Schedule.Run (stages hΩ) Ω req (K+3))
      (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state) (g : ℝ → ℂ),
      0 ∈ (r.a 0).state.family ∧
      (r.a 0).state.o.u = Jet.seed Ω b K ∧
      (∀ l, StageSupply r.u r.R Ω (req.U l) (req.q l)) ∧
      (∀ n, initial r p n = (Set.Ico (0:ℝ) 1).indicator (fun _ => (1:ℂ))) ∧
      (∀ n, let m := momentAt (r.a n).state.o; (∀ z : ℂ, HasSum (fun k => z^(k+1)*m k) (1-Ω z * Complex.exp (r.u n z))) ∧
              (∀ k ≤ K, m k = b k) ∧ m (K+1) = 1) ∧
      (∀ k, ∀ᶠ n in atTop, momentAt (r.a n).state.o k =
        ∫ t, density r p n t * ((liftFn r p n (p n).a)^[k] (initial r p 0)) t) ∧
      Integrable g volume ∧ (∀ t < 0, g t = 0) ∧
      (∀ t, ‖g t‖ ≤ ‖densityVec r p 0‖ + 4) ∧
      (∫ t in Set.Ico (0:ℝ) 1, g t) = b 0 ∧
      1 ≤ (∫ t, ‖g t‖) * orbitCap r (K+1) ∧
      (∀ n t, ‖density r p n t - g t‖ ≤ 4*(1/2:ℝ)^n) ∧
      ∀ n, (∫ t, ‖g t - density r p n t‖) ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨o,hu,hp,_,_⟩ := old_seed hΩ (Jet.seed Ω b K)
  have mark : ((stages hΩ).p (seedState o)).coeff (K+3) ≠ 0 := by
    change o.u.coeff _ ≠ 0
    rw [hu,seed_mark]
    exact one_ne_zero
  obtain ⟨r,eq⟩ := Schedule.construct (stages hΩ) hΩ h0 (by omega : 0 < K+3)
    req (seedState o) trivial mark
  let p := fun n => Classical.choice (show Nonempty
    (Visit n (r.a n).state (r.a (n+1)).state) from (r.follows n).link)
  have ident0 : (r.a 0).state.o.P = ident := by rw [eq];exact hp
  have hm (n : ℕ) : let m := momentAt (r.a n).state.o; (∀ z : ℂ, HasSum (fun k => z^(k+1)*m k) (1-Ω z * Complex.exp (r.u n z))) ∧
                       (∀ k ≤ K, m k = b k) ∧ m (K+1) = 1 := by
    let a := (r.a n).state.o
    have hjet (i) (hi : i ≤ K+3) : a.u.coeff i = (Jet.seed Ω b K).coeff i := by
      have h := r.jet n i hi
      rw [eq] at h
      exact Eq.trans (show a.u.coeff i = o.u.coeff i from h) (congrArg (fun q : ℂ[X] => q.coeff i) hu)
    have az : a.u.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero,hjet 0 (by omega),coeff_zero_eq_eval_zero,seed_zero h0]
    have hs (z : ℂ) : HasSum (fun k => z^(k+1) * momentAt a k)
        (1-Ω z * Complex.exp (a.u.eval z)) := by
      simp_rw [momentAt,a.coeff]
      convert full_series (negDet_entire hΩ a.u) z using 1
      rw [negDet,negDet,h0,az,Complex.exp_zero]
      ring
    exact ⟨hs,Jet.moments hΩ h0 hjet _ hs⟩
  obtain ⟨g,hg,hl,hb,he,hu',hd⟩ :=
    limit_row r p ident0 (fun n => (hm n).2.1 0 (Nat.zero_le _))
  exact ⟨r,p,g,by rw [eq];simp [seedState],by rw [eq];exact hu,r.supply,unit_interval r p ident0,hm,
    lifted_matching r p,hg,hl,hb,he,nonzero r p (fun n => (hm n).2.2) hg hd,hu',hd⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
