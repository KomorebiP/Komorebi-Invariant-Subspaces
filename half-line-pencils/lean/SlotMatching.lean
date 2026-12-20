module
public import HalfLineSpectrum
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

open Descent

/-- Complete a partial matching on the finite prefix, keeping only
coordinates where both the input and its partner are on that prefix. -/
theorem complete_prefix {k m : ℕ} (σ : Equiv.Perm (Fin k)) (s : Finset (Fin k))
    (h : ∀ i ∈ s, i.val < m ∧ (σ i).val < m) :
    ∃ τ : Equiv.Perm (Fin m), ∀ i ∈ s, ∀ hi : i.val < m, (τ ⟨i.val,hi⟩).val = (σ i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨τ,hτ⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨ha,hb⟩ := h i (Finset.mem_insert_self _ _)
    let a : Fin m := ⟨i.val,ha⟩
    let b : Fin m := ⟨(σ i).val,hb⟩
    refine ⟨τ.trans (Equiv.swap (τ a) b),?_⟩
    intro j hj hj'
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hs
    · change (Equiv.swap (τ a) b (τ a)).val = _
      rw [Equiv.swap_apply_left]
    have ne : j ≠ i := fun e => hi (e ▸ hs)
    have ne₁ : τ ⟨j.val,hj'⟩ ≠ τ a :=
      fun e => ne (Fin.ext (congrArg (@Fin.val m) (τ.injective e)))
    have ne₂ : τ ⟨j.val,hj'⟩ ≠ b :=
      fun e => ne (σ.injective (Fin.ext ((hτ j hs hj').symm.trans (congrArg Fin.val e))))
    rw [Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]
    exact hτ _ hs _

theorem all_heads {m : ℕ} (hm : 0 < m) {v w : Space} (hv : Inside m v) (hw : Inside m w) (k : ℕ) :
    Descent.matching (head v k) (head w k) ≤ Descent.matching (head v m) (head w m) := by
  classical
  obtain ⟨σ,hσ⟩ := best (head v k) (head w k)
  let s := Finset.univ.filter fun i : Fin k => i.val < m ∧ (σ i).val < m
  have hs : ∀ i ∈ s, i.val < m ∧ (σ i).val < m := fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨τ,hτ⟩ := complete_prefix σ s hs
  rw [hσ,← Finset.sum_subset (Finset.subset_univ s) (f := fun i => ‖head v k i‖ * ‖head w k (σ i)‖)
    (fun i _ hi => by
      unfold head
      by_cases h : i.val < m
      · have hn : m ≤ (σ i).val := not_lt.mp fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hh⟩)
        rw [hw _ hn,norm_zero,mul_zero]
      · rw [hv _ (le_of_not_gt h),norm_zero,zero_mul])]
  apply le_trans _ (Descent.bound (head v m) (head w m) τ)
  let f : Fin k → Fin m := fun i => ⟨i.val % m,Nat.mod_lt _ hm⟩
  apply Finset.sum_le_sum_of_injOn f ?_ (Finset.subset_univ _)
  · intro i hi
    have eq : f i = ⟨i.val,(hs i hi).1⟩ := Fin.ext (Nat.mod_eq_of_lt (hs i hi).1)
    simp only [head,eq,hτ i hi,le_refl]
  · intro i _ _
    positivity
  · intro i hi j hj eq
    have e := congrArg Fin.val eq
    change i.val % m = j.val % m at e
    rwa [Nat.mod_eq_of_lt (hs i hi).1,Nat.mod_eq_of_lt (hs j hj).1,← Fin.ext_iff] at e

def price (n : ℕ) (v w : Space) :=
  rate n * Descent.matching (head v (widthAt r p n)) (head w (widthAt r p n))

theorem price_nonneg (n : ℕ) (v w : Space) : 0 ≤ price r p n v w :=
  mul_nonneg (rate_pos n).le ((norm_nonneg _).trans (pairing _ _))

theorem price_children (n : ℕ) (v w : Space) :
    (price r p n (child r p n 0 v) (child r p n 0 w) +
      price r p n (child r p n (p n).link.H v) (child r p n (p n).link.H w))/2 ≤
        price r p (n+1) v w := by
  let m := widthAt r p n
  let k := widthAt r p (n+1)
  let a := offset r p n
  have ho : m ≤ a ∧ a+m ≤ k := offset_le r p n
  let f : Bool × Fin m → Fin k := fun x =>
    ⟨if x.1 then x.2.val else a+x.2.val,by have := x.2.isLt;split <;> omega⟩
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have e := congrArg Fin.val h
    cases b <;> cases c <;> simp [f] at e ⊢ <;> omega
  have l (x : Space) : head (child r p n 0 x) m = fun i => head x k (f (true,i)) := by
    funext i
    unfold head
    rw [child_at r p n 0 x i.isLt,zero_mul,zero_add]
    rfl
  have ri (x : Space) : head (child r p n (p n).link.H x) m = fun i => head x k (f (false,i)) := by
    funext i
    unfold head
    rw [child_at r p n _ x i.isLt]
    rfl
  unfold price
  have sc := scaled_slots (head v k) (head w k) f inj (rate n) (rate_pos n).le
  rw [← l v,← l w,← ri v,← ri w,← show rate (n+1) = rate n / 2 by unfold rate;rw [pow_succ];ring] at sc
  exact sc

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
