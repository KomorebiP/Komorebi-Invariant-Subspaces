module
public import RowGrowth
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

variable {s y : State Ω} {n : ℕ} (v : Visit n s y)

namespace Visit

def row := chi (v.link.c.basis v.link.hρ) (negDet Ω s.o.u) v.link.c.m

theorem col_inside (i : ℕ) (hi : i < v.link.c.m) : Inside v.link.c.m (columnVec s.o.P i) := by
  intro k hk
  change s.o.P.A k i = _
  rw [← v.link.oldP]
  exact v.link.c.left i hi k hk

theorem retained_power {i : ℕ} (hi : i < v.link.c.m) :
    (v.a^i) (startVec s.o) = (operator s.o ^ i) (startVec s.o) := by
  by_cases h0 : i = 0
  · subst i;rw [pow_zero,pow_zero]
  ext j
  rw [a,cut_pow v.link.oldP v.link.oldU v.link.masses v.link.hρ (by omega : 0 < i)]
  split
  · rfl
  · rw [start_orbit,BoundedContinuousFunction.smul_apply,v.col_inside i hi j (by omega),smul_zero]

theorem row_head {x : Space} (h : Inside v.link.c.m x) :
    v.row x = s.o.ψ x := by
  rw [row,v.link.step.data.prev]
  apply congrArg s.o.ψ
  ext i
  rw [Cut.basis,Cut.reassemble _ _ _ le_rfl]
  split
  · rfl
  · exact (h _ (by omega)).symm

theorem match_at {i : ℕ} (hi : i < v.link.c.m) :
    momentAt s.o i = v.row ((v.a ^ i) (startVec s.o)) := by
  rw [v.retained_power hi,start_orbit]
  exact (v.row_head (x := (mass s.o.l s.o.p 0 i:ℂ) • columnVec s.o.P i)
    (fun j hj => by rw [BoundedContinuousFunction.smul_apply,v.col_inside i hi j hj,smul_zero])).symm

end Visit

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

theorem cut_large (j : ℕ) : j < (p j).link.c.m := by
  induction j with
  | zero => exact (p 0).link.c.pos
  | succ j ih =>
    have h := cuts_grow r p j
    omega

theorem matching (i : ℕ) :
    ∀ᶠ n in atTop, momentAt (r.a n).state.o i =
      (p n).row (((p n).a^i) (startVec (r.a n).state.o)) := by
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (p n).match_at (hn.trans_lt (cut_large r p n))

include p in
theorem start_uniform (j : ℕ) :
    ‖startVec (r.a j).state.o‖ ≤ ‖startVec (r.a 0).state.o‖ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (start_bound (p j)).trans ih

include p in
theorem row_uniform (j : ℕ) :
    ‖(r.a j).state.o.ψ‖ + 2*(1/2:ℝ)^j ≤ ‖(r.a 0).state.o.ψ‖ + 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le := ((p j).selection.poly.2.1).le.trans (theta_le (r.a j).state j)
    rw [pow_succ]
    linarith [row_growth (p j)]

include p in
theorem moments_uniform (j i : ℕ) :
    ‖momentAt (r.a j).state.o i‖ ≤
      ((‖(r.a 0).state.o.ψ‖ + 2)*‖startVec (r.a 0).state.o‖) * ‖operator (r.a j).state.o ^ i‖ := by
  have le : ‖(r.a j).state.o.ψ‖ ≤ ‖(r.a 0).state.o.ψ‖ + 2 :=
    (le_add_of_nonneg_right (by positivity)).trans (row_uniform r p j)
  exact (raw_bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul le (start_uniform r p j) (norm_nonneg _) (by positivity)) (norm_nonneg _))

end Budget

end Block
end Krylov
end TQ.Bands
end
