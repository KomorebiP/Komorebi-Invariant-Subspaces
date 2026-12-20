module
public import JointPayoff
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


def excess (n : ℕ) (z : Space) (b : ℝ) :=
  rate n * ∑ i ∈ Finset.range (widthAt r p n), max (‖z i‖ - b) 0

def shortfall (n : ℕ) (z : Space) (b : ℝ) (x : Space) :=
  rate n * ∑ i ∈ Finset.range (widthAt r p n), max (‖z i‖ - b - ‖x i‖) 0

theorem short_nn (n : ℕ) (z : Space) (b : ℝ) (x : Space) :
    0 ≤ shortfall r p n z b x :=
  mul_nonneg (rate_pos _).le (Finset.sum_nonneg fun _ _ => le_max_right _ _)

theorem excess_copy (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) {b : ℝ} (hb : 0 ≤ b) :
    excess r p (n+1) (copyAt r p n x) b = excess r p n x b := by
  have h := copy_joined r p n hx
  rw [excess,excess,← Finset.sum_subset (kept_subset r p n)
    (f := fun i => max (‖copyAt r p n x i‖ - b) 0)
    (fun i _ hi => by rw [h.2.2 i hi,norm_zero,max_eq_right (sub_nonpos.mpr hb)]),kept_sum]
  have e : (∑ i ∈ Finset.range (widthAt r p n), max (‖copyAt r p n x i‖ - b) 0) =
      ∑ i ∈ Finset.range (widthAt r p n), max (‖x i‖ - b) 0 := Finset.sum_congr rfl fun i hi => by
    rw [h.1 _ (Finset.mem_range.mp hi)]
  have e' : (∑ i ∈ Finset.range (widthAt r p n), max (‖copyAt r p n x (offset r p n+i)‖ - b) 0) =
      ∑ i ∈ Finset.range (widthAt r p n), max (‖x i‖ - b) 0 := Finset.sum_congr rfl fun i hi => by
    rw [h.2.1 _ (Finset.mem_range.mp hi)]
  rw [e,e',rate,rate,pow_succ]
  ring

theorem ref_tiny (x : spanSteps r p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, SimpleAt r p j x.val ∧
      capped r p j (refAt r p x j) (lowerLevel j) ≤ δ := by
  obtain ⟨m,hm⟩ := (show Dyadic r p x.val from x.property)
  have lim : Tendsto lowerLevel atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have ht := lim.const_mul (rate m * (widthAt r p m : ℝ))
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop m,ht.eventually_lt_const hδ] with j hj he
  refine ⟨SimpleAt.later r p hm hj,?_⟩
  have e (b : ℝ) (hb : 0 ≤ b) :
      capped r p j (refAt r p x j) b = capped r p m (refAt r p x m) b := by
    clear he
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [ref_copy r p x (SimpleAt.later r p hm hj),
        capped_copy r p j (ref_in r p x j) hb,ih]
  rw [e _ (positive_lower j).le]
  exact (capped_le r p m _ _).trans he.le

theorem short_children (n : ℕ) (x z : Space) (hz : Inside (widthAt r p n) z) (b : ℝ) :
    (shortfall r p n z b (child r p n 0 x) +
      shortfall r p n z b (child r p n (p n).link.H x))/2 ≤ shortfall r p (n+1) (copyAt r p n z) b x := by
  let y := copyAt r p n z
  let f := fun i => max (‖y i‖ - b - ‖x i‖) 0
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (kept_subset r p n) (fun _ _ _ => le_max_right _ _)
  rw [kept_sum] at h
  have e (j : ℕ) (hj : j = 0 ∨ j = (p n).link.H) :
      shortfall r p n z b (child r p n j x) =
      rate n * ∑ i ∈ Finset.range (widthAt r p n), f (j*(p n).link.d+i) := by
    unfold shortfall
    apply congrArg
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have eq := DFunLike.congr_fun (child_copy r p n hz j hj) i
    rw [child_at r p n _ _ hi'] at eq
    unfold f y
    rw [child_at r p n _ _ hi',eq]
  rw [e 0 (.inl rfl),e _ (.inr rfl),← mul_add,shortfall,
    show rate (n+1) = rate n / 2 by unfold rate;rw [pow_succ];ring,
    div_mul_eq_mul_div]
  simp only [zero_mul,zero_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (rate_pos n).le) (by norm_num)


theorem short_visible (n : ℕ) (x z : Space) (b : ℝ) (hb : 0 ≤ b)
    (h : shortfall r p n z b x + capped r p n z (lowerLevel n) < excess r p n z b) :
    ∃ i < widthAt r p n, lowerLevel n ≤ ‖x i‖ := by
  by_contra! hn
  apply h.not_ge
  rw [excess,shortfall,capped,← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Finset.sum_le_sum
  intro i hi
  have he := hn i (Finset.mem_range.mp hi)
  have u := positive_lower n
  have v := norm_nonneg (z i)
  have w := le_max_left (‖z i‖ - b - ‖x i‖) (0:ℝ)
  have f := le_max_right (‖z i‖ - b - ‖x i‖) (0:ℝ)
  apply max_le <;> rw [add_min] <;> apply le_min <;> linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
