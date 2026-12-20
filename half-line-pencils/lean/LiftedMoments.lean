module
public import CellAverages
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


theorem unit_interval (h : (r.a 0).state.o.P = ident) (n : ℕ) :
    initial r p n = (Set.Ico (0:ℝ) 1).indicator (fun _ => (1:ℂ)) := by
  rw [common_vector]
  funext t
  rw [initial,step_eq,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (show 0 < widthAt r p 0 from (p 0).link.c.pos))]
  · have h0 : tile r p 0 0 = Set.Ico 0 1 := by
      change cell 0 0 = _
      simp [interval]
    rw [h0,startVec,h]
    rfl
  intro i _ ne
  rw [startVec,h,show columnVec ident 0 i = 0 from ite_eq_right ne]
  simp

theorem orbit_inside (n k : ℕ) : Inside (widthAt r p n)
    (((p n).a ^ k) (startVec (r.a n).state.o)) := by
  by_cases hk : k = 0
  · subst k
    rw [pow_zero]
    exact (p n).col_inside 0 (p n).link.c.pos
  intro i hi
  unfold widthAt at hi
  rw [Visit.a,cut_pow (p n).link.oldP (p n).link.oldU (p n).link.masses
    (p n).link.hρ (by omega : 0 < k),ite_eq_right (not_lt_of_ge hi)]

theorem lifted_orbit (n k : ℕ) :
    (liftFn r p n (p n).a)^[k] (initial r p 0) =
      stepFunction r p n (((p n).a ^ k) (startVec (r.a n).state.o)) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,← common_vector r p n]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',mul_apply_eq_comp]
    unfold liftFn
    rw [sample_step r p n (orbit_inside r p n k)]

theorem lifted_matching (k : ℕ) :
    ∀ᶠ n in atTop, momentAt (r.a n).state.o k =
      ∫ t, density r p n t * ((liftFn r p n (p n).a)^[k] (initial r p 0)) t := by
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [lifted_orbit,orbit_integral r p (hn.trans_lt (cut_large r p n))]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
