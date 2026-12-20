module
public import SplitPair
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


theorem leaf_front (n : ℕ) {q : ℂ[X]} (hq : q ∈ (p n).R) :
    ‖aeval (p (n+1)).a q‖ ≤ 1 := by
  have hd := (r.a (n+1)).state.dvd q ((family_grows r p n).2.1 hq)
  let T := aeval (p (n+1)).a q
  have unit (x : Space) (hx : ‖x‖ ≤ 1) : ‖T x‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro i
    unfold T
    by_cases hi : i < widthAt r p (n+1)
    · rw [cut_polynomial r p (n+1) q x i hi]
      exact ((p n).good q hq).2.2.1 x (fun j => (x.norm_coe_le_norm j).trans hx) i
    obtain ⟨u,e⟩ := hd
    rw [e,sq,mul_assoc,map_mul,aeval_X,mul_apply_eq_comp,
      acts_inside r p (n+1) _ i (le_of_not_gt hi),norm_zero]
    exact zero_le_one
  apply ContinuousLinearMap.opNorm_le_bound T zero_le_one
  intro x
  by_cases h : x = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have e := unit ((‖x‖:ℂ)⁻¹ • x) (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne'])
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn] at e
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hn).mp e

theorem Paired.add {A B U V : Op Space} (h₁ : Paired A B) (h₂ : Paired U V) :
    Paired (A+U) (B+V) := by
  intro i j
  exact congrArg₂ (· + ·) (h₁ i j) (h₂ i j)

theorem paired_part (n j : ℕ) {q : ℂ[X]} (hq : X^2 ∣ q) :
    Paired (frontOp r p n j q) (partOp r p n j q) := by
  let d := (p n).link.d
  have h := (paired_advance r p n (paired_cut r p n)).poly (advance_inside r p n _)
    (advance_inside r p n _) hq
  have c : Commute (aeval (advance r p n (p n).a) q) (project d j) := by
    rw [Commute,SemiconjBy,aeval_eq_sum_range,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,((advance_commute r p n j (p n).a).pow_left i).eq]
  intro k i
  have he : project d j (atom i) = if i/d = j then atom i else 0 := by
    ext l
    rw [project_at]
    by_cases hl : l = i
    · subst l;split <;> rfl
    · have z : atom i l = 0 := ite_eq_right hl
      split_ifs <;> simp [z]
  rw [frontOp,partOp,← c.eq,mul_apply_eq_comp,he,mul_apply_eq_comp,project_at]
  unfold d
  split <;> simp [h k i]

theorem price_test (n : ℕ) (v w : Space) (hw : Inside (widthAt r p n) w)
    {A B : Op Space} (h : Paired A B) (ha : ‖A‖ ≤ C) (hb : ‖B‖ ≤ C) :
    pay r p n v (B w) ≤ C * price r p n v w := by
  let m := widthAt r p n
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => B (atom j.val) i.val
  have hr (i : Fin m) : ∑ j, ‖Q i j‖ ≤ C := by
    change ∑ j : Fin m, ‖B (atom j.val) i.val‖ ≤ C
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖B (atom j) i.val‖)]
    exact (row_norm B i.val m).trans hb
  have hs (j : Fin m) : ∑ i, ‖Q i j‖ ≤ C := by
    simp only [Q,Matrix.of_apply,← h j.val]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖A (atom i) j.val‖)]
    exact (row_norm A j.val m).trans ha
  have e (i : Fin m) : Q.mulVec (head w m) i = B w i.val := by
    change ∑ j : Fin m, B (atom j.val) i.val * w j.val = atRow i.val (B w)
    rw [Fin.sum_univ_eq_sum_range (fun j => B (atom j) i.val * w j)]
    conv_rhs => rw [finite_expand hw,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm,map_smul,map_smul];rfl
  have le := (Complex.re_le_norm _).trans
    (Endpoint.test Q (head w m) (head v m) ((norm_nonneg _).trans hb) hr hs)
  simp only [e] at le
  rw [Descent.symmetric] at le
  rw [pay_symm,pay,price,mul_left_comm C,← Fin.sum_univ_eq_sum_range (fun j => B w j * v j)]
  exact mul_le_mul_of_nonneg_left le (rate_pos n).le

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
