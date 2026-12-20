module
public import ClippedLoss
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


theorem short_witness (u : ℕ → Space) (f : spanSteps r p) (b : ℝ) (hb : 0 ≤ b)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ᶠ j in atTop, d ≤ excess r p j (refAt r p f j) b ∧
      shortfall r p j (refAt r p f j) b (u j) ≤ d/32) : Witness r p u := by
  let L := fun j => shortfall r p j (refAt r p f j) b
  refine ⟨fun j x => 4 * L j x / d,
    fun j x => div_nonneg (mul_nonneg (by norm_num) (short_nn r p j _ _ _)) hd.le,?_⟩
  filter_upwards [he,ref_tiny r p f (show 0 < d/4 by positivity)] with j hj h
  have avg (x : Space) :
      (L j (child r p j 0 x) + L j (child r p j (p j).link.H x))/2 ≤ L (j+1) x := by
    unfold L
    rw [ref_copy r p f h.1]
    exact short_children r p j x _ (ref_in r p f j) b
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [← add_div,div_right_comm,div_le_div_iff_of_pos_right hd]
    linarith [avg x]
  · intro x hx
    rw [div_lt_iff₀ hd,one_mul] at hx
    have vis (k : ℕ) (hk : k = 0 ∨ k = (p j).link.H) :
        ∃ i < widthAt r p j, lowerLevel j ≤ ‖x (k*(p j).link.d+i)‖ := by
      have l : L j (child r p j k x) ≤ 2 * L (j+1) x := by
        have n (t : ℕ) : 0 ≤ L j (child r p j t x) := short_nn r p j _ _ _
        rcases hk with rfl|rfl <;> linarith [n 0,n (p j).link.H,avg x]
      have g : L j (child r p j k x) + capped r p j (refAt r p f j) (lowerLevel j) <
          excess r p j (refAt r p f j) b := by linarith [h.2,hj.1]
      obtain ⟨i,hi,hi'⟩ := short_visible r p j _ _ b hb g
      rw [child_at r p j _ _ hi] at hi'
      exact ⟨i,hi,hi'⟩
    obtain ⟨i,hi,hi'⟩ := vis _ (.inl rfl)
    obtain ⟨m,hm,hm'⟩ := vis _ (.inr rfl)
    rw [zero_mul,zero_add] at hi'
    exact ⟨Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (hi.trans (p j).link.step.data.larger),hi'⟩⟩,
      Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (hm.trans (p j).link.step.data.larger),rfl⟩,hm'⟩⟩⟩
  · rw [div_le_iff₀ hd]
    unfold L
    linarith [hj.2]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
