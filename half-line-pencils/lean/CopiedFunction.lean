module
public import DyadicCells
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
variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

open scoped Classical in
def stepFunction (n : ℕ) (x : Space) (t : ℝ) :=
  ∑ i ∈ Finset.range (widthAt r p n), if t ∈ tile r p n i then x i else 0

theorem step_value (n : ℕ) (x : Space) {i : ℕ} (hi : i < widthAt r p n)
    {t : ℝ} (ht : t ∈ tile r p n i) : stepFunction r p n x t = x i := by
  classical
  rw [stepFunction,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact ite_eq_left ht
  · intro j hj ne
    exact ite_eq_right fun h => ne ((order r p n).2 j (Finset.mem_range.mp hj) i hi
      (distinct h ht))

theorem off_step (n : ℕ) (x : Space) {t : ℝ}
    (ht : ∀ i < widthAt r p n, t ∉ tile r p n i) : stepFunction r p n x t = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (ht i (Finset.mem_range.mp hi))

def dup (n : ℕ) (x : Space) : Seq :=
  flat (p n).link.d (slot 0 x + slot (p n).link.H x)

theorem dup_even (n : ℕ) (x : Space) {i : ℕ} (hi : i < widthAt r p n) :
    dup r p n x i = x i := by
  have hd := hi.trans (p n).link.step.data.larger
  have h := flat_at (slot 0 x + slot (p n).link.H x) 0 hd
  rw [zero_mul,zero_add,Pi.add_apply,slot,slot,ite_eq_left rfl,
    ite_eq_right (p n).height.ne,add_zero] at h
  exact h

theorem dup_odd (n : ℕ) (x : Space) {i : ℕ} (hi : i < widthAt r p n) :
    dup r p n x (offset r p n+i) = x i := by
  have hd := hi.trans (p n).link.step.data.larger
  have h := flat_at (slot 0 x + slot (p n).link.H x) (p n).link.H hd
  rw [Pi.add_apply,slot,slot,ite_eq_right (p n).height.ne',ite_eq_left rfl,zero_add] at h
  exact h

theorem dup_zero (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x)
    (i : ℕ) (hi : widthAt r p n ≤ i)
    (hj : ∀ k < widthAt r p n, i ≠ offset r p n + k) : dup r p n x i = 0 := by
  let d := (p n).link.d
  have he : i/d*d + i%d = i := by rw [Nat.mul_comm,Nat.div_add_mod]
  change (slot 0 x + slot (p n).link.H x) (i/d) (i%d) = 0
  rw [Pi.add_apply,slot,slot]
  by_cases h : i/d = 0
  · rw [ite_eq_left h,ite_eq_right (by rw [h];exact (p n).height.ne : i/d ≠ (p n).link.H),add_zero]
    rw [h,zero_mul,zero_add] at he
    exact hx _ (he.symm ▸ hi)
  rw [ite_eq_right h,zero_add]
  split
  next e =>
    rw [e] at he
    exact hx _ (not_lt.mp (fun hk => hj (i%d) hk he.symm))
  · rfl

theorem same_function (n : ℕ) {x y : Space} (hx : Inside (widthAt r p n) x)
    (hy : ⇑y = dup r p n x) :
    stepFunction r p (n+1) y = stepFunction r p n x := by
  funext t
  have le := offset_le r p n
  by_cases ht : ∃ i < widthAt r p n, t ∈ tile r p n i
  · obtain ⟨i,hi,h⟩ := ht
    rw [step_value r p n x hi h]
    rw [tile_split r p n hi] at h
    rcases h with h|h
    · rw [step_value r p (n+1) y (i := i) (by omega) h,hy,dup_even r p n x hi]
    · rw [step_value r p (n+1) y (i := offset r p n + i) (by omega) h,hy,dup_odd r p n x hi]
  push Not at ht
  rw [off_step r p n x ht,stepFunction]
  apply Finset.sum_eq_zero
  intro i _
  split
  next h =>
    rw [hy]
    refine dup_zero r p n hx i ?_ ?_
    · exact not_lt.mp fun hi => ht i hi (by rw [tile_split r p n hi];exact Or.inl h)
    · intro k hk e
      apply ht k hk
      rw [tile_split r p n hk,← e]
      exact Or.inr h
  · rfl

def initial (n : ℕ) := stepFunction r p n (startVec (r.a n).state.o)

theorem common_vector (n : ℕ) : initial r p n = initial r p 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    refine same_function r p n ((p n).col_inside 0 (p n).link.c.pos) ?_
    exact (col _ _).trans (p n).link.copied

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
