module
public import ComparisonTail
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H : ℕ} {σ : ℕ → ℂ}


abbrev BlockMatrix (H : ℕ) := Matrix (Fin (H+1)) (Fin (H+1)) (Op Space)

def pull (A : BlockMatrix H) (g : ℕ → Functional) (j : ℕ) : Functional :=
  if h : j ≤ H then ∑ i : Fin (H+1), (g i.val).comp (A i ⟨j,by omega⟩)
  else g j

theorem pull_on (A : BlockMatrix H) (g : ℕ → Functional) (j : Fin (H+1)) :
    pull A g j.val = ∑ i : Fin (H+1), (g i.val).comp (A i j) := by
  rw [pull,dite_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem pull_bound (A : BlockMatrix H) {C : ℝ}
    (ha : ∀ i, ∑ j, ‖A i j‖ ≤ C) (g v : ℕ → Functional) :
    ∑ j ∈ Finset.range (H+1), ‖pull A g j - pull A v j‖ ≤
      C * ∑ j ∈ Finset.range (H+1), ‖g j - v j‖ := by
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  calc
    _ ≤ ∑ j : Fin (H+1), ∑ i : Fin (H+1), ‖g i.val-v i.val‖ * ‖A i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [pull_on,pull_on,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have e : (g i.val).comp (A i j) - (v i.val).comp (A i j) =
          (g i.val - v i.val).comp (A i j) := rfl
      rw [e]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum,mul_comm C]
      exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)

theorem CloseRows.pull {g v : ℕ → Functional} {r C : ℝ} (h : CloseRows g v r)
    (A : BlockMatrix H) (hC : 1 ≤ C) (ha : ∀ i, ∑ j, ‖A i j‖ ≤ C) :
    CloseRows (Krylov.pull A g) (Krylov.pull A v) (C*r) := by
  let a := fun i => ‖Krylov.pull A g i - Krylov.pull A v i‖
  let b := fun i => ‖g i - v i‖
  have same : (fun i => a (i+(H+1))) = (fun i => b (i+(H+1))) := by
    funext i
    simp only [a,b,Krylov.pull,dite_eq_right (by omega : ¬ i+(H+1) ≤ H)]
  have sb : Summable b := h.1
  have sa : Summable a := by
    rw [← summable_nat_add_iff (H+1),same]
    exact (summable_nat_add_iff _).mpr sb
  refine ⟨sa,lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h.2 (by linarith : 0 < C))⟩
  change ∑' i, a i ≤ C * ∑' i, b i
  rw [← sa.sum_add_tsum_nat_add (H+1),← sb.sum_add_tsum_nat_add (H+1),mul_add,same]
  exact add_le_add (pull_bound A ha g v)
    (le_mul_of_one_le_left (tsum_nonneg fun _ => norm_nonneg _) hC)

def doubleRow (H : ℕ) (g : Functional) (j : ℕ) : Functional :=
  (if j = 0 then (1/2:ℂ) • g else 0) + if j = H then (1/2:ℂ) • g else 0

theorem pull_identity (g : ℕ → Functional) :
    pull (1 : BlockMatrix H) g = g := by
  funext j
  by_cases h : j ≤ H
  · let k : Fin (H+1) := ⟨j,by omega⟩
    change pull (1 : BlockMatrix H) g k.val = g k.val
    rw [pull_on,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [Matrix.one_apply,ite_eq_left rfl]; rfl
    · intro i _ ne
      rw [Matrix.one_apply,ite_eq_right ne]
      exact ContinuousLinearMap.ext fun x => by simp
  · rw [pull,dite_eq_right h]

theorem pull_product (A B : BlockMatrix H) (g : ℕ → Functional) :
    pull B (pull A g) = pull (A*B) g := by
  funext j
  by_cases h : j ≤ H
  · let k : Fin (H+1) := ⟨j,by omega⟩
    change pull B (pull A g) k.val = pull (A*B) g k.val
    rw [pull_on,pull_on]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply,ContinuousLinearMap.comp_apply,pull_on,
      Matrix.mul_apply,map_sum,mul_apply_eq_comp]
    rw [Finset.sum_comm]
  · simp [pull,h]

theorem pull_leading (σ : ℕ → ℂ) (F : Frame) (f : ℂ → ℂ) (d : ℕ) :
    pull (substMatrix H (F.step d) (V H σ)) (doubleRow H (chi F f d)) =
      leading F f d H σ := by
  let A := substMatrix H (F.step d) (V H σ)
  let g := chi F f d
  funext j
  by_cases hj : j ≤ H
  · let k : Fin (H+1) := ⟨j,by omega⟩
    change pull A (doubleRow H g) k.val = _
    rw [pull_on,leading,dite_eq_left hj]
    apply ContinuousLinearMap.ext
    intro x
    have term (i : Fin (H+1)) :
        (doubleRow H g i.val).comp (A i k) x =
        (if i = 0 then (1/2:ℂ) * g (A i k x) else 0) +
          if i = Fin.last H then (1/2:ℂ) * g (A i k x) else 0 := by
      simp only [ContinuousLinearMap.comp_apply,doubleRow,add_apply,Fin.ext_iff,
        Fin.val_zero,Fin.val_last]
      split <;> split <;> rfl
    rw [sum_apply,Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _),ContinuousLinearMap.comp_apply,hinge,map_mul,aeval_C,
      ← Algebra.smul_def,map_add,smul_apply,add_apply,map_smul,map_add,smul_eq_mul,mul_add]
    rfl
  · rw [pull,dite_eq_right hj,leading,dite_eq_right hj,doubleRow,
      ite_eq_right (by omega : j ≠ 0),ite_eq_right (by omega : j ≠ H),add_zero]

theorem double_close {g v : Functional} {r : ℝ} (hh : 0 < H) (h : ‖g-v‖ < r) :
    CloseRows (doubleRow H g) (doubleRow H v) r := by
  let z := ‖g-v‖/2
  have e : (fun j => ‖doubleRow H g j-doubleRow H v j‖) =
      fun j => (if j=0 then z else 0) + if j=H then z else 0 := by
    funext j
    have a : ‖(1/2:ℂ) • g - (1/2:ℂ) • v‖ = z := by
      have e : (1/2:ℂ) • g - (1/2:ℂ) • v = (1/2:ℂ) • (g-v) := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [sub_apply,smul_apply,smul_eq_mul,mul_sub]
      rw [e,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
      unfold z;ring
    by_cases h0 : j = 0
    · rw [h0,doubleRow,doubleRow,ite_eq_left rfl,ite_eq_left rfl,
        ite_eq_right (Ne.symm hh.ne'),ite_eq_right (Ne.symm hh.ne'),add_zero,add_zero,a,
        ite_eq_left rfl,ite_eq_right (Ne.symm hh.ne'),add_zero]
    by_cases h1 : j = H
    · simp only [doubleRow,ite_eq_right h0,ite_eq_left h1,zero_add,a]
    · simp [doubleRow,h0,h1]
  have a := hasSum_ite_eq (0:ℕ) z
  have b := hasSum_ite_eq H z
  unfold CloseRows
  rw [e]
  have c := a.add b
  exact ⟨c.summable,c.tsum_eq.trans_lt (by unfold z;linarith)⟩

theorem recovery {d : ℕ} {F : Frame} {f : ℂ → ℂ} {g : ℕ → Functional}
    {C r : ℝ} (hH : 0 < H) (hC : 1 ≤ C)
    (hb : Both (fun i j => joint d (F.step d) (back H σ d i j)) C)
    (hd : F.step d ^ d = 0) (h : CloseRows g (leading F f d H σ) r) :
    CloseRows (pull (substMatrix H (F.step d) (back H σ d)) g)
      (doubleRow H (chi F f d)) (C*r) := by
  let B := substMatrix H (F.step d) (back H σ d)
  have le (i) : ∑ j, ‖B i j‖ ≤ C :=
    (Finset.sum_le_sum (fun j _ => (le_max_left _ _ : ‖B i j‖ ≤
      joint d (F.step d) (back H σ d i j)))).trans (hb.1 i)
  have u := h.pull B hC le
  unfold B at u
  rw [← pull_leading,pull_product,(inverse_at hH σ _ hd).2,pull_identity] at u
  exact u

end Krylov
end TQ.Bands
end
