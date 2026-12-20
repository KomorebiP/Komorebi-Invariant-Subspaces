module
public import BoundedInverse
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
variable {a d H J : ℕ} {p : Two} {f : ℂ → ℂ} {w : ℕ → ℝ} {β : ℝ}
open Jet


theorem proj_dual (F : Frame) (x : Space) {i : ℕ} (hi : i < d) :
    F.r i (Cut.project F d x) = F.r i x := by
  simp [Cut.project,F.dual,spike,mul_ite,hi]

theorem projected_moment (F : Frame) (x : Space) (k : ℕ) :
    chi F f d ((F.step d ^ k) (Cut.project F d x)) =
      chi F f d ((F.step d ^ k) x) := by
  by_cases hk : k = 0
  · rw [hk,pow_zero,one_apply_eq_self,one_apply_eq_self,
      chi,Frame.fit,sum_apply,sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_apply,smul_apply,proj_dual F x (Finset.mem_range.mp hi)]
  rw [F.expand d k (by omega),F.expand d k (by omega) x]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [proj_dual F x ((Finset.mem_range.mp hi).trans_le (Nat.sub_le _ _))]

/-- Evaluate the whole comparison functional on any bounded input. -/
theorem comparison (F : Frame) (hp : graded a p) (d j : ℕ) (x : Space) :
    compareRow F f p a d w j x =
      chi F f d ((aeval (F.step d) (row Complex.exp p j)) x) / (product w j:ℂ) := by
  let A := aeval (F.step d) (row Complex.exp p j)
  have scale (y : Space) : chi F f d (A y) =
      ∑ k ∈ Finset.range (j*a+1),
        array p (j,k) * chi F f d ((F.step d ^ k) y) := by
    rw [show A = _ from aeval_eq_sum_range' (Nat.lt_succ_of_le (hp.row Complex.exp j)) (F.step d),
      sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_apply,map_smul]
    rfl
  have unchanged : chi F f d (A (Cut.project F d x)) = chi F f d (A x) := by
    rw [scale,scale]
    exact Finset.sum_congr rfl fun k _ => by rw [projected_moment]
  change _ = chi F f d (A x) / _
  rw [← unchanged,Cut.project,map_sum,map_sum,Finset.sum_div]
  have eu : compareRow F f p a d w j x =
      ∑ i ∈ Finset.range d, F.r i x * compareRow F f p a d w j (F.x i) := by
    rw [compareRow,Frame.fit,sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    change _ = F.r i x * F.fit d (predicted f p a d w j) (F.x i)
    rw [smul_apply,smul_eq_mul,F.fit_at _ (Finset.mem_range.mp hi),mul_comm]
  rw [eu]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,smul_eq_mul,scale,predicted_on F a j (Finset.mem_range.mp hi),mul_div_assoc]

namespace Krylov
variable (σ : ℕ → ℂ)

theorem col_real (hH : 0 < H) (β : ℝ) (k : ℕ) (i : Fin (H+1)) :
    col (coupling H β σ) H k i.val =
      C (((β/32:ℝ):ℂ)^k) * ((W H σ ^ k) i 0 + (W H σ ^ k) i (Fin.last H)) := by
  induction k generalizing i with
  | zero =>
    rw [col_zero,pow_zero,pow_zero,map_one,one_mul,Matrix.one_apply,Matrix.one_apply]
    simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last]
    split_ifs <;> first | omega | ring
  | succ k ih =>
    rw [col_succ,← Fin.sum_univ_eq_sum_range,pow_succ' (W H σ),Matrix.mul_apply,Matrix.mul_apply,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih,coupling,dite_eq_left (Nat.le_of_lt_succ i.isLt),
      dite_eq_left (Nat.le_of_lt_succ j.isLt),pow_succ,map_mul]
    simp only [Fin.eta]
    ring

theorem early_entry (hH : 0 < H) (β : ℝ) (j : Fin (H+1)) :
    Bands.entry (coupling H β σ) H j.val =
      C (((β/32:ℝ):ℂ)^j.val) * (C (1/2:ℂ) * (V H σ 0 j + V H σ (Fin.last H) j)) := by
  have h₁ := col_real σ hH β j.val 0
  have h₂ := col_real σ hH β j.val (Fin.last H)
  rw [Fin.val_zero] at h₁
  rw [Fin.val_last] at h₂
  rw [Bands.entry,h₁,h₂,V,
    Matrix.of_apply,Matrix.of_apply]
  ring

end Krylov

namespace Krylov
variable (σ : ℕ → ℂ)

def interpolant (H : ℕ) (β : ℝ) (σ : ℕ → ℂ) (J : ℕ) :=
  xi (kernelPoly (coupling H β σ) H) J

def hinge (H : ℕ) (σ : ℕ → ℂ) (j : Fin (H+1)) :=
  C (1/2:ℂ) * (V H σ 0 j + V H σ (Fin.last H) j)

theorem hinge_match (hH : 0 < H) (hJ : H ≤ J) (β : ℝ) (j : Fin (H+1)) :
    row Complex.exp (interpolant H β σ J) j.val =
      C (((β/32:ℝ):ℂ)^j.val) * hinge H σ j := by
  have hj : j.val ≤ H := Nat.le_of_lt_succ j.isLt
  rw [interpolant,matching (constant_zero _ _) (hj.trans hJ),hinge,← early_entry σ hH β j,
      coeff_add,coeff_one,kernelPoly,segment_coeff,ite_eq_left hj]
  by_cases he : j.val = 0
  · rw [he,ite_eq_left rfl,ite_eq_left rfl,add_zero,Bands.entry,col_zero,col_zero,
      ite_eq_left (Or.inl rfl),ite_eq_left (Or.inr rfl)]
    rw [← map_one (C : ℂ →+* ℂ[X]),← map_add,← map_mul]
    norm_num
  · rw [ite_eq_right he,ite_eq_right he,zero_add]

theorem match_zero {j : ℕ} (hj : H < j) (hJ : j ≤ J) (β : ℝ) :
    row Complex.exp (interpolant H β σ J) j = 0 := by
  rw [interpolant,matching (constant_zero _ _) hJ,coeff_add,coeff_one,
    ite_eq_right (by omega),kernelPoly,segment_coeff,ite_eq_right (by omega),zero_add]

theorem shape (H : ℕ) (β : ℝ) (J : ℕ) :
    graded (maxOrder (coupling H β σ) H) (interpolant H β σ J) :=
  xi_graded (order_kernel (bounded_order _ _)) _

end Krylov

namespace Krylov

def leading (F : Frame) (f : ℂ → ℂ) (d H : ℕ) (σ : ℕ → ℂ) (j : ℕ) : Functional :=
  if h : j ≤ H then
    (chi F f d).comp (aeval (F.step d) (hinge H σ ⟨j,by omega⟩))
  else 0

theorem leading_eq {σ : ℕ → ℂ} (hH : 0 < H) (hJ : H ≤ J)
    (hβ : 0 < β) (hw : ∀ i < H, w i = β/32)
    (F : Frame) {j : ℕ} (hj : j ≤ J) :
    compareRow F f (interpolant H β σ J) (maxOrder (coupling H β σ) H) d w j =
      leading F f d H σ j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comparison F (shape σ H β J)]
  by_cases e : j ≤ H
  · let i : Fin (H+1) := ⟨j,by omega⟩
    have prod : product w j = (β/32)^j := by
      rw [product,Finset.prod_congr rfl (g := fun _ => β/32) (fun k hk =>
        hw k ((Finset.mem_range.mp hk).trans_le e))]
      simp [div_pow]
    have nz : (((β/32:ℝ):ℂ)^j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast
      (show 0 < β/32 by positivity).ne')
    have hh := hinge_match σ hH hJ β i
    change row _ _ j = C (((β/32:ℝ):ℂ)^j) * hinge H σ i at hh
    rw [hh,prod,Complex.ofReal_pow,map_mul,aeval_C,← Algebra.smul_def,
      smul_apply,map_smul,smul_eq_mul,leading,dite_eq_left e,ContinuousLinearMap.comp_apply]
    exact mul_div_cancel_left₀ _ nz
  · rw [match_zero σ (by omega : H < j) hj,map_zero,zero_apply,map_zero,
      zero_div,leading,dite_eq_right e,zero_apply]

end Krylov

end TQ.Bands
end
