module
public import Descent
public import Mathlib.Analysis.Convex.Birkhoff
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Endpoint
open Descent
variable {D : Type*} [Fintype D]

/-- Fill row and column deficits by a single nonnegative matrix of rank
at most one, including the case of zero total deficit. -/
theorem fill [DecidableEq D] (M : Matrix D D ℝ) (h : ∀ i j, 0 ≤ M i j)
    (r : ∀ i, ∑ j, M i j ≤ 1) (c : ∀ j, ∑ i, M i j ≤ 1) :
    ∃ N ∈ doublyStochastic ℝ D, ∀ i j, M i j ≤ N i j := by
  classical
  let a := fun i => 1 - ∑ j, M i j
  let b := fun j => 1 - ∑ i, M i j
  have ha (i) : 0 ≤ a i := sub_nonneg.mpr (r i)
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr (c j)
  let s := ∑ i, a i
  have se : ∑ j, b j = s := by
    simp only [s,a,b,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hn : 0 ≤ s := Finset.sum_nonneg (fun i _ => ha i)
  by_cases hz : s = 0
  · refine ⟨M,mem_doublyStochastic_iff_sum.mpr ⟨h,?_,?_⟩,fun _ _ => le_rfl⟩
    · intro i
      have e : a i ≤ 0 := hz ▸ (show a i ≤ s from
        Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))
      exact le_antisymm (r i) (sub_nonpos.mp e)
    · intro j
      have e : b j ≤ ∑ i, b i := Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j)
      rw [se,hz] at e
      exact le_antisymm (c j) (sub_nonpos.mp e)
  let N : Matrix D D ℝ := Matrix.of fun i j => M i j + a i*b j/s
  have le (i j) : M i j ≤ N i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (ha _) (hb _)) hn)
  refine ⟨N,mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (h i j).trans (le i j),?_,?_⟩,le⟩
  · intro i
    simp only [N,Matrix.of_apply,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
    rw [se,mul_div_cancel_right₀ _ hz]
    exact add_sub_cancel _ _
  · intro j
    simp only [N,Matrix.of_apply,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
    rw [show ∑ i, a i = s from rfl,mul_comm s,mul_div_cancel_right₀ _ hz]
    exact add_sub_cancel _ _

theorem estimate [DecidableEq D] {M : Matrix D D ℝ} (h : M ∈ doublyStochastic ℝ D) (x y : D → ℂ) :
    ∑ i, ∑ j, M i j * ‖x j‖ * ‖y i‖ ≤ matching y x := by
  classical
  obtain ⟨w,hw,hs,eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  have one (σ : Equiv.Perm D) :
      ∑ i, ∑ j, (w σ • σ.permMatrix ℝ) i j * ‖x j‖ * ‖y i‖ ≤ w σ * matching y x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (bound y x σ) (hw σ))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp [Equiv.toPEquiv_apply,mul_ite,mul_assoc,mul_comm]
  calc
    _ = ∑ σ, ∑ i, ∑ j, (w σ • σ.permMatrix ℝ) i j * ‖x j‖ * ‖y i‖ := by
      rw [← eq,Finset.sum_comm (f := fun σ i => ∑ j, (w σ • σ.permMatrix ℝ) i j * ‖x j‖ * ‖y i‖)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm (γ := Equiv.Perm D)]
      simp only [Matrix.sum_apply,Finset.sum_mul]
    _ ≤ ∑ σ, w σ * matching y x := Finset.sum_le_sum fun σ _ => one σ
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- A bound in the two endpoint matrix norms implies the same bound for
the matching functional. All dimensions and complex phases are arbitrary. -/
theorem endpoints (A : Matrix D D ℂ) (x y : D → ℂ) {C : ℝ} (hc : 0 < C)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ C) (hs : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    matching (A.mulVec x) y ≤ C * matching x y := by
  classical
  let M : Matrix D D ℝ := Matrix.of fun i j => ‖A i j‖/C
  have h₁ (i) : ∑ j, M i j ≤ 1 := by
    simp only [M,Matrix.of_apply,← Finset.sum_div,div_le_one hc,hr]
  have h₂ (j) : ∑ i, M i j ≤ 1 := by
    simp only [M,Matrix.of_apply,← Finset.sum_div,div_le_one hc,hs]
  obtain ⟨N,hn,le⟩ := fill M (fun i j => div_nonneg (norm_nonneg _) hc.le) h₁ h₂
  obtain ⟨σ,hσ⟩ := best (A.mulVec x) y
  have perm : matching (fun i => y (σ i)) x ≤ matching y x := by
    obtain ⟨τ,ht⟩ := best (fun i => y (σ i)) x
    rw [ht]
    refine le_trans ?_ (bound y x (σ.symm.trans τ))
    rw [← Equiv.sum_comp σ (fun i => ‖y i‖ * ‖x ((σ.symm.trans τ) i)‖)]
    simp
  rw [hσ,symmetric x y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((estimate hn x _).trans perm) hc.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ j, A i j * x j‖ * ‖y (σ i)‖ ≤ _
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have le' := (div_le_iff₀ hc).mp (show ‖A i j‖ / C ≤ N i j from le i j)
  rw [norm_mul]
  calc
    _ ≤ N i j * C * ‖x j‖ * ‖y (σ i)‖ := by gcongr
    _ = _ := by ring

theorem test (A : Matrix D D ℂ) (x y : D → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ C) (hs : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    ‖∑ i, A.mulVec x i * y i‖ ≤ C * matching x y := by
  classical
  rcases hc.eq_or_lt with e | h
  · subst C
    have zero : A = 0 := by
      ext i j
      exact norm_le_zero_iff.mp ((Finset.single_le_sum (fun k _ => norm_nonneg (A i k))
        (Finset.mem_univ j)).trans (hr i))
    simp [zero]
  · exact (pairing _ _).trans (endpoints A x y h hr hs)

/-- Use the sum of the two child optima as the ideal parent value.
A simultaneous row and column approximation to its matrix costs only
the endpoint error times the parent matching, with the parent cell size. -/
theorem split (P Q : Matrix D D ℂ) (x y : D → ℂ) {C m u v h : ℝ} (hc : 0 ≤ C)
    (hm : 0 ≤ m) (hr : ∀ i, ∑ j, ‖(Q-P) i j‖ ≤ C)
    (hs : ∀ j, ∑ i, ‖(Q-P) i j‖ ≤ C)
    (ideal : (u+v)/2 = m*(∑ i, Q.mulVec x i * y i).re)
    (chosen : m*(∑ i, P.mulVec x i * y i).re ≤ h) :
    (u+v)/2 ≤ h + C * (m * matching x y) := by
  have bound := (Complex.re_le_norm _).trans (test (Q-P) x y hc hr hs)
  simp only [Matrix.sub_mulVec,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Complex.sub_re] at bound
  rw [ideal]
  linarith [mul_le_mul_of_nonneg_left bound hm]

end Endpoint
end TQ
end
