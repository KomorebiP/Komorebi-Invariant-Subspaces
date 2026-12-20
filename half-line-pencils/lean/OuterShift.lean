module
public import FiniteBlocks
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
variable {C M D A η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


/-- Split off the single step leaving the first H+1 positions. -/
def outsideMove (H : ℕ) (u : ℕ → ℝ) (x : Blocks) (k : ℕ) : Space :=
  if k ≤ H then 0 else (u (k-1) : ℂ) • x (k-1)

theorem stays {A : BlockMatrix H} (u : ℕ → ℝ) (x : Blocks) :
    action A (outsideMove H u x) = outsideMove H u x := by
  funext i
  rw [action]
  split
  next hi =>
    rw [outsideMove,ite_eq_left hi]
    exact Finset.sum_eq_zero fun j _ => by
      rw [outsideMove,ite_eq_left (Nat.le_of_lt_succ j.isLt),map_zero]
  · rfl


theorem outside_estimate {t : Op Space} (ht : ∀ x, Inside d (t x))
    (P : Square H) (hv : Both (fun i j => joint d t (P i j)) C)
    (hC : 1 ≤ C) (hβ : 0 < β) (hu : ∀ j, 0 < u j ∧ u j ≤ β)
    (low : u H * C ≤ β) :
    Small d (fun x => outsideMove H u (action (substMatrix H t P) x)) (β+β) := by
  intro x
  let y := action (substMatrix H t P) x
  let z := outsideMove H u y
  constructor
  · intro hx k
    have hy : Sup y (C*1) := matrix_sup hC _ P hv hx
    change ‖outsideMove H u (action (substMatrix H t P) x) k‖ ≤ _
    rw [outsideMove]
    split
    · rw [norm_zero];positivity
    next hk =>
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu _).1]
      by_cases e : k-1 = H
      · rw [e]
        have a := mul_le_mul_of_nonneg_left (hy H) (hu H).1.le
        rw [mul_one] at a
        exact a.trans (low.trans (by linarith))
      · rw [action,dite_eq_right (by omega : ¬ k-1 ≤ H)]
        exact (mul_le_of_le_one_right (hu _).1.le (hx _)).trans
          ((hu _).2.trans (by linarith))
  intro hx
  have hy : Sum d y (C*1) := matrix_sum hC ht P hv hx
  refine ⟨?_,?_⟩
  · intro k j hj
    change z k j = 0
    unfold z
    rw [outsideMove]
    split
    · rfl
    · rw [BoundedContinuousFunction.smul_apply,hy.1 _ j hj,smul_zero]
  have le (k : ℕ) : size₁ d (z (k+1)) ≤
      (if k = H then β else 0) + β * size₁ d (x k) := by
    unfold z
    rw [outsideMove]
    split
    next h =>
      rw [size_zero,ite_eq_right (by omega),zero_add]
      exact mul_nonneg hβ.le (pos _ _)
    next h =>
      rw [size_scale,Complex.norm_real,Real.norm_eq_abs,Nat.add_sub_cancel,abs_of_pos (hu _).1]
      by_cases e : k = H
      · subst k
        have a := (Finset.single_le_sum (f := fun i => size₁ d (y i))
          (fun i _ => pos _ _) (Finset.mem_range.mpr (Nat.lt_succ_self H))).trans (hy.2 (H+1))
        rw [mul_one] at a
        rw [ite_eq_left rfl]
        exact (mul_le_mul_of_nonneg_left a (hu H).1.le).trans
          (low.trans (le_add_of_nonneg_right (mul_nonneg hβ.le (pos _ _))))
      · have a : y k = x k := by unfold y;rw [action,dite_eq_right (by omega)]
        rw [ite_eq_right e,zero_add,a]
        exact mul_le_mul_of_nonneg_right (hu k).2 (pos _ _)
  intro n
  change ∑ i ∈ Finset.range n, size₁ d (z i) ≤ _
  cases n with
  | zero => rw [Finset.sum_range_zero];positivity
  | succ n =>
    rw [Finset.sum_range_succ',show z 0 = 0 by simp [z,outsideMove],size_zero,add_zero]
    refine (Finset.sum_le_sum (fun i _ => le i)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq']
    exact add_le_add (by split <;> first | exact le_rfl | exact hβ.le)
      (mul_le_of_le_one_right hβ.le (hx.2 _))

theorem inside_move (t : Op Space) (H : ℕ) (δ : ℝ)
    (he : ∀ i < H, u i = δ) (x : Blocks) :
    blockMove u x = (δ:ℂ) • finiteAct (substMatrix H t (J H)) x + outsideMove H u x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    rw [Pi.add_apply,Pi.smul_apply,outsideMove,ite_eq_left hi,add_zero]
    have a : finiteAct (substMatrix H t (J H)) x i =
        ∑ j : Fin (H+1), if i = j.val+1 then x j.val else 0 := by
      refine (finite_at _ _ k).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [subst_entry,J,Matrix.of_apply]
      dsimp only [k]
      split <;> simp
    rw [a]
    cases i with
    | zero => simp [blockMove]
    | succ i =>
      rw [blockMove,he _ (by omega),Finset.sum_eq_single_of_mem
        (⟨i,by omega⟩ : Fin (H+1)) (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun e => hj (Fin.ext (Nat.succ.inj e).symm))
  · rw [Pi.add_apply,Pi.smul_apply,finiteAct,ite_eq_right hi,smul_zero,zero_add,
      outsideMove,ite_eq_right hi]
    cases i with
    | zero => omega
    | succ i => simp [blockMove]

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}

def moved (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start) (x : Blocks) :=
  P.change (blockMove P.data.data.u (P.change.symm x))

theorem moved_formula (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (he : ∀ i < H, P.data.data.u i = β/32) (x : Blocks) :
    let t := (c.basis hρ).step d
    moved P x = ((β/32:ℝ):ℂ) • finiteAct (substMatrix H t (W H σ)) x +
      outsideMove H P.data.data.u (action (substMatrix H t (back H σ d)) x) := by
  intro t
  rw [moved,inside_move t H (β/32) he,map_add,map_smul]
  have form (z : Blocks) : P.change z = action (substMatrix H t (V H σ)) z := rfl
  have e : V H σ * J H = W H σ * V H σ := (intertwine _ _).symm
  rw [form,form,stays,finite_mul,← map_mul,e,map_mul,← finite_comp,← form,
    P.change.apply_symm_apply]
  rfl

theorem moved_power (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (x : Blocks) (hx : Supported d x) :
    (P.S^d) x = (amp η ρ d:ℂ) • moved P x := by
  have h : Supported d (P.change.symm x) :=
    action_preserves (step_inside c hρ P.data.larger.le) (back H σ d) hx
  have e := P.power (P.change.symm x) h
  rw [P.change.apply_symm_apply] at e
  exact e

end Block
end Krylov
end TQ.Bands
end
