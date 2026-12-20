module
public import ExcessTests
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

theorem excess_witness (x : Probe) (f : spanSteps r p) (hf : ‖form (coreStep r p f)‖ ≤ 1)
    (hd : 0 < ‖intoOne r p f‖) (hm : 1 ≤ M)
    (he : ∀ j, excess r p j (grid r p j x) M ≤ (x (coreStep r p f)).re -
      M * ‖intoOne r p f‖ + ‖intoOne r p f‖/32) :
    Witness r p (fun j => grid r p j x) := by
  let d := ‖intoOne r p f‖
  let L := fun j v => excess r p j v M + M*d - pay r p j (refAt r p f j) v
  have nonneg (j) (hj : SimpleAt r p j f.val) (v) : 0 ≤ L j v := by
    have e := excess_cost r p j v _ ((ref_bound r p f hj).trans hf) M
    rw [ref_norm r p f hj] at e
    exact sub_nonneg.mpr e
  let D := fun j v => 4 * max (L j v) 0 / d
  refine ⟨D,fun j v => div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hd.le,?_⟩
  filter_upwards [ref_late r p f,eventually_ge_atTop 1] with j hj hn
  have hj' := SimpleAt.later r p hj.1 (Nat.le_succ j)
  have e (v) : D j v = 4 * L j v / d := by
    unfold D
    rw [max_eq_left (nonneg j hj.1 v)]
  have k (v) : D (j+1) v = 4 * L (j+1) v / d := by
    unfold D
    rw [max_eq_left (nonneg _ hj' v)]
  have avg (v : Space) :
      (L j (child r p j 0 v) + L j (child r p j (p j).link.H v))/2 ≤ L (j+1) v := by
    have a := Joined.average r p (copy_joined r p j (ref_in r p f j)) v
    rw [← ref_copy r p f hj.1,pay_symm r p (j+1),pay_symm r p j (child r p j 0 v),
      pay_symm r p j (child r p j (p j).link.H v)] at a
    unfold L
    linarith [excess_children r p j v M]
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [e,e,k,← add_div,div_right_comm,div_le_div_iff_of_pos_right hd]
    linarith [avg v]
  · intro v h
    rw [k,div_lt_iff₀ hd,one_mul] at h
    have vis (a : ℕ) (ha : a = 0 ∨ a = (p j).link.H) :
        ∃ i < widthAt r p j, lowerLevel j ≤ ‖v (a*(p j).link.d+i)‖ := by
      have l : L j (child r p j a v) ≤ 2 * L (j+1) v := by
        have g (t : ℕ) := nonneg j hj.1 (child r p j t v)
        rcases ha with rfl|rfl <;> linarith [g 0,g (p j).link.H,avg v]
      by_contra! no
      have hb : pay r p j (refAt r p f j) (child r p j a v) ≤ 1/2*d := by
        have le : lowerLevel j ≤ 1/2 := by
          have ht : (1:ℝ) ≤ j := by exact_mod_cast hn
          rw [lowerLevel,div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        refine (pay_bound r p j _ _ (C := 1/2) ?_).trans_eq (congrArg (1/2 * ·) (ref_norm r p f hj.1))
        intro i hi
        rw [child_at r p j _ _ hi]
        exact (no i hi).le.trans le
      have hu : 0 ≤ excess r p j (child r p j a v) M :=
        mul_nonneg (rate_pos _).le (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      have dd : 0 < d := hd
      have ge := le_mul_of_one_le_left dd.le hm
      have t : L j (child r p j a v) < d/2 := by linarith
      unfold L at t
      linarith
    obtain ⟨i,hi,hi'⟩ := vis _ (.inl rfl)
    obtain ⟨m,hm,hm'⟩ := vis _ (.inr rfl)
    rw [zero_mul,zero_add] at hi'
    exact ⟨Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (hi.trans (p j).link.step.data.larger),hi'⟩⟩,
      Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (hm.trans (p j).link.step.data.larger),rfl⟩,hm'⟩⟩⟩
  · rw [e,div_le_iff₀ hd]
    unfold L
    rw [grid_pay r p j _ (ref_in r p f j),ref_patch r p f hj.1]
    unfold d
    linarith [he j]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
