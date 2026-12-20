module
public import PolynomialDescent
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

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

include p in
theorem reserve_decreases (j : ℕ) :
    reserve r (j+1) ≤ reserve r j :=
  (le_add_of_nonneg_left (positive_charge j (r.a j).state.pos).le).trans (reserve_step r p j)

theorem gain_reduce {n : ℕ} {v w : Space} {a b : ℝ}
    (h : gain r p n v w M a) (le : M ≤ D) (lo : b ≤ a) : gain r p n v w D b := by
  obtain ⟨q,hq,he,hf⟩ := h
  exact ⟨q,hq,he.trans le,lo.trans hf⟩

theorem gain_induction (n : ℕ) (a : ℝ) (ha : 0 < a)
    (loss : ℕ → Space → Space → ℝ)
    (leaf : ∀ v w, Inside (widthAt r p n) v → Inside (widthAt r p n) w → ‖w‖ ≤ 1 →
      gain r p n v w 1 (a * (1 - loss n v w)))
    (avg : ∀ j ≥ n, ∀ v w,
      (loss j (child r p j 0 v) (child r p j 0 w) +
        loss j (child r p j (p j).link.H v) (child r p j (p j).link.H w))/2 ≤ loss (j+1) v w)
    {m : ℕ} (hm : n ≤ m) {v w : Space}
    (hv : Inside (widthAt r p m) v) (hw : Inside (widthAt r p m) w) (hw' : ‖w‖ ≤ 1) :
    gain r p m v w (1 + (reserve r n - reserve r m))
      (a * (1-loss m v w) - (reserve r n - reserve r m)*massAtLevel r p m v) := by
  induction m, hm using Nat.le_induction generalizing v w with
  | base => simpa using leaf v w hv hw hw'
  | succ j hj ih =>
    have test := combine r p j hw' (ih (child_in r p j 0 v) (child_in r p j 0 w)
      ((child_bound r p j _ _).trans hw'))
      (ih (child_in r p j (p j).link.H v) (child_in r p j (p j).link.H w)
        ((child_bound r p j _ _).trans hw'))
    have anti : Antitone (reserve r) := antitone_nat_of_succ_le (reserve_decreases r p)
    have h := reserve_step r p j
    refine gain_reduce r p test (by linarith) ?_
    have h₁ := mul_le_mul_of_nonneg_left (avg j hj v w) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (mass_children r p j v) (sub_nonneg.mpr (anti hj))
    have h₃ := mul_le_mul_of_nonneg_right h (mass_pos r p (j+1) v)
    linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
