module
public import LeafPayoff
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

def kept (n : ℕ) :=
  Finset.range (widthAt r p n) ∪
    (Finset.range (widthAt r p n)).image (offset r p n + ·)

theorem kept_subset (n : ℕ) : kept r p n ⊆ Finset.range (widthAt r p (n+1)) := by
  have h := offset_le r p n
  intro i hi
  rw [kept,Finset.mem_union,Finset.mem_image] at hi
  rw [Finset.mem_range]
  rcases hi with ha|⟨k,ha,rfl⟩ <;> rw [Finset.mem_range] at ha <;> omega

theorem kept_sum {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℕ → E) :
    ∑ i ∈ kept r p n, f i = ∑ i ∈ Finset.range (widthAt r p n), f i +
      ∑ i ∈ Finset.range (widthAt r p n), f (offset r p n+i) := by
  have h := (offset_le r p n).1
  rw [kept,Finset.sum_union,Finset.sum_image]
  · exact fun _ _ _ _ e => Nat.add_left_cancel e
  · rw [Finset.disjoint_left]
    intro i hi h'
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h'
    rw [Finset.mem_range] at hi
    omega

def child (n j : ℕ) (x : Space) :=
  chop (widthAt r p n) (chunk (p n).link.d x j)

theorem child_in (n j : ℕ) (x : Space) : Inside (widthAt r p n) (child r p n j x) :=
  fun _i hi => ite_eq_right (not_lt_of_ge hi)

theorem child_bound (n j : ℕ) (x : Space) : ‖child r p n j x‖ ≤ ‖x‖ :=
  ((chop _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (chop_norm _)).trans
    (part_bound x (p n).link.d j))

theorem child_at (n j : ℕ) (x : Space) {i : ℕ} (hi : i < widthAt r p n) :
    child r p n j x i = x (j*(p n).link.d + i) := by
  rw [child,chop_at,ite_eq_left hi,chunk_at,ite_eq_left (hi.trans (p n).link.step.data.larger)]

theorem child_sub (n j : ℕ) (x y : Space) :
    child r p n j (x-y) = child r p n j x - child r p n j y := by
  ext i
  by_cases hi : i < widthAt r p n
  · rw [child_at r p n j _ hi,BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.sub_apply,child_at r p n j _ hi,child_at r p n j _ hi]
  have h := le_of_not_gt hi
  rw [BoundedContinuousFunction.sub_apply,child_in r p n j _ _ h,child_in r p n j _ _ h,
    child_in r p n j _ _ h,sub_zero]

def massAtLevel (n : ℕ) (x : Space) := rate n * size₁ (widthAt r p n) x

theorem mass_pos (n : ℕ) (x : Space) : 0 ≤ massAtLevel r p n x :=
  mul_nonneg (rate_pos _).le (pos _ _)

theorem mass_children (n : ℕ) (x : Space) :
    (massAtLevel r p n (child r p n 0 x) +
      massAtLevel r p n (child r p n (p n).link.H x))/2 ≤ massAtLevel r p (n+1) x := by
  have e (j : ℕ) : size₁ (widthAt r p n) (child r p n j x) =
      ∑ i ∈ Finset.range (widthAt r p n), ‖x (j*(p n).link.d+i)‖ :=
    Finset.sum_congr rfl fun i hi => by rw [child_at r p n j x (Finset.mem_range.mp hi)]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖x i‖)
    (kept_subset r p n) (fun _ _ _ => norm_nonneg _)
  rw [kept_sum] at h
  unfold massAtLevel
  rw [e,e,← mul_add,show rate (n+1) = rate n / 2 by unfold rate;rw [pow_succ];ring,
    div_mul_eq_mul_div]
  simp only [zero_mul,zero_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (rate_pos n).le) (by norm_num)

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def Joined (n : ℕ) (x y z : Space) : Prop :=
  (∀ i < widthAt r p n, z i = x i) ∧
  (∀ i < widthAt r p n, z (offset r p n+i) = y i) ∧
  ∀ i ∉ kept r p n, z i = 0

theorem copy_joined (n : ℕ) {x : Space} (h : Inside (widthAt r p n) x) :
    Joined r p n x x (copyAt r p n x) := by
  refine ⟨fun i hi => dup_even r p n x hi,fun i hi => dup_odd r p n x hi,?_⟩
  intro i hi
  simp only [kept,Finset.mem_union,Finset.mem_range,Finset.mem_image] at hi
  exact dup_zero r p n h i (not_lt.mp fun e => hi (.inl e)) (fun k hk e => hi (.inr ⟨k,hk,e.symm⟩))

theorem Joined.average {n : ℕ} {x y z : Space} (h : Joined r p n x y z) (v : Space) :
    pay r p (n+1) v z = (pay r p n (child r p n 0 v) x +
      pay r p n (child r p n (p n).link.H v) y)/2 := by
  have he : (∑ i ∈ Finset.range (widthAt r p (n+1)), v i * z i) =
      (∑ i ∈ Finset.range (widthAt r p n), child r p n 0 v i * x i) +
      ∑ i ∈ Finset.range (widthAt r p n), child r p n (p n).link.H v i * y i := by
    rw [← Finset.sum_subset (kept_subset r p n) (f := fun i => v i * z i)
      (fun i _ hi => by rw [h.2.2 _ hi,mul_zero]),kept_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [h.1 i (Finset.mem_range.mp hi),child_at r p n _ _ (Finset.mem_range.mp hi),
          zero_mul,zero_add]
    · exact Finset.sum_congr rfl fun i hi => by
        rw [h.2.1 i (Finset.mem_range.mp hi),child_at r p n _ _ (Finset.mem_range.mp hi)]
        rfl
  unfold pay rate
  rw [he,Complex.add_re,pow_succ]
  ring

theorem pay_symm (n : ℕ) (v w : Space) : pay r p n v w = pay r p n w v := by
  unfold pay
  rw [show (∑ i ∈ Finset.range (widthAt r p n), v i * w i) = ∑ i ∈ Finset.range (widthAt r p n),
    w i * v i from Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]

theorem pay_bound (n : ℕ) (v w : Space) {C : ℝ} (h : ∀ i < widthAt r p n, ‖w i‖ ≤ C) :
    pay r p n v w ≤ C * massAtLevel r p n v := by
  rw [pay,massAtLevel,mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    (rate_pos _).le
  rw [size₁,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h _ (Finset.mem_range.mp hi)) (norm_nonneg _)

theorem pay_gap (n : ℕ) (v w : Space) {S T : Op Space} (h : ‖S-T‖ ≤ C) (hw : ‖w‖ ≤ 1) :
    pay r p n v (T w) ≤ pay r p n v (S w) + C * massAtLevel r p n v := by
  have le : ‖(T-S) w‖ ≤ C := by
    refine ((T-S).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ?_)
    rwa [norm_sub_rev]
  have e := pay_bound r p n v ((T-S) w) (fun i _ => (((T-S) w).norm_coe_le_norm i).trans le)
  simp only [pay,sub_apply,BoundedContinuousFunction.sub_apply,mul_sub,Finset.sum_sub_distrib,
    Complex.sub_re,mul_sub] at e
  unfold pay
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
