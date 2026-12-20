module
public import LebesgueRows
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


def startStep : spanSteps r p :=
  ⟨initial r p 0,0,startVec (r.a 0).state.o,(p 0).col_inside 0 (p 0).link.c.pos,rfl⟩

def start := intoOne r p (startStep r p)

theorem stage_iterate (n k : ℕ) :
    ∃ f : spanSteps r p, (direct r p n ^ k) (start r p) = intoOne r p f ∧
      f.val = (stageAct r p n)^[k] (initial r p 0) := by
  induction k with
  | zero => rw [pow_zero];exact ⟨startStep r p,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨f,he,hf⟩ := ih
    rw [pow_succ',mul_apply_eq_comp,he,direct,lift_eq r p _ _ _ (paired_cut r p n),
      Function.iterate_succ_apply',← hf]
    exact ⟨_,rfl,rfl⟩

theorem stage_match (k : ℕ) :
    ∀ᶠ n in atTop, momentAt (r.a n).state.o k = cutRow r p n ((direct r p n ^ k) (start r p)) := by
  filter_upwards [stage_matching r p k] with n hn
  obtain ⟨f,he,hf⟩ := stage_iterate r p n k
  rw [he,cutRow_eval,hf,hn]

def assembled (zero : (r.a 0).state.o.u.eval 0 = 0)
    (series : ∀ n z, HasSum (fun k => z^(k+1) * momentAt (r.a n).state.o k)
      (1-Ω z*Complex.exp (r.u n z))) : Stages OneSpace Space (start r p) Ω where
  B := direct r p
  f := cutRow r p
  cuts := by
    obtain ⟨_,_,ht,_⟩ := endpoint_limits r p
    exact ht.cauchySeq
  rows := rows_cauchy r p
  A n := operator (r.a n).state.o
  m n := momentAt (r.a n).state.o
  u := r.u
  moment := stage_match r p
  series := series
  bounded := by
    let a := (r.a 0).state.o
    let W := (‖a.ψ‖ + 2)*‖startVec a‖
    refine ⟨max (‖operator a‖+2) W,by positivity,fun n => ?_,fun n k => ?_⟩
    · exact (le_add_of_nonneg_right (by positivity)).trans
        ((model_bound r p n).trans (le_max_left _ _))
    · exact (moments_uniform r p n k).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _))
  sparse := by
    intro ε hε
    obtain ⟨k,hk,h⟩ := common_sparse r p ε hε
    exact ⟨k,hk,h.mono fun _ a => ⟨a.1,a.2.2⟩⟩
  entire := fun _ => Polynomial.differentiable _
  normalized := by
    intro n
    unfold Schedule.Run.u
    rw [← Polynomial.coeff_zero_eq_eval_zero,r.jet n 0 (Nat.zero_le _),
      Polynomial.coeff_zero_eq_eval_zero]
    exact zero
  R := r.R
  ordered := r.ordered
  grows := fun n => (r.a n).grows
  circle := fun n => (r.a n).circle
  step := fun n => (r.follows n).small

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
