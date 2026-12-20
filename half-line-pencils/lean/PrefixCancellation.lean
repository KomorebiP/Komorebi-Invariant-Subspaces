module
public import KrylovCoupling
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands.Krylov
open TQ.Jet
set_option maxHeartbeats 600000
variable {H L : ℕ}

/-- A prefix of the product. The entries here are in units of δ. -/
def factors (σ : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range n, (1 - C (σ i)*X)

def reciprocal (σ : ℕ → ℂ) (n : ℕ) (z : ℂ) := ((factors σ n).eval z)⁻¹
def h (σ : ℕ → ℂ) (n k : ℕ) := coeffAt (reciprocal σ n) k

variable (σ : ℕ → ℂ)

theorem fsucc (n : ℕ) :
    factors σ (n+1) = factors σ n * (1-C (σ n)*X) := Finset.prod_range_succ _ _

@[simp] theorem fzero (n : ℕ) : (factors σ n).eval 0 = 1 := by
  induction n with
  | zero => simp [factors]
  | succ n ih => simp [fsucc,ih]

theorem hol (n : ℕ) : AnalyticAt ℂ (reciprocal σ n) 0 :=
  ((factors σ n).differentiable.analyticAt _).inv (by simp)

@[simp] theorem hzero (n : ℕ) : h σ n 0 = 1 := by
  simp [h,coeffAt,reciprocal]

theorem empty (k : ℕ) : h σ 0 (k+1) = 0 := by
  have he : reciprocal σ 0 = fun z => (1:ℂ[X]).eval z := by
    funext z
    simp [reciprocal,factors]
  rw [h,he,poly_coeff,coeff_one,ite_eq_right (by omega)]

theorem taylor_remainder {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      g z - (trunc n (coeffAt g)).eval z = z^n * a z := by
  apply (vanish hg ((trunc n _).differentiable.analyticAt 0)).mp
  intro i hi
  rw [poly_coeff,coeff_trunc,ite_eq_left hi]

theorem hsucc (n k : ℕ) :
    h σ (n+1) (k+1) = h σ n (k+1) + σ n * h σ (n+1) k := by
  let b := trunc (k+2) (h σ (n+1))
  let p := b - C (σ n) * b * X
  obtain ⟨a,ha,he⟩ := taylor_remainder (hol σ (n+1)) (k+2)
  have e : coeffAt (reciprocal σ n) (k+1) = p.coeff (k+1) := by
    rw [← poly_coeff]
    apply (vanish (n := k+2) (hol σ n) (p.differentiable.analyticAt 0)).mpr _ _ (by omega)
    refine ⟨fun z => a z * (1 - σ n * z),
      ha.mul (analyticAt_const.fun_sub (analyticAt_const.mul analyticAt_id)),?_⟩
    have hn : ∀ᶠ z in 𝓝 (0:ℂ), 1 - σ n * z ≠ 0 :=
      (show ContinuousAt (fun z => 1-σ n*z) 0 by fun_prop).eventually_ne (by simp)
    filter_upwards [hn,he] with z hz ez
    change reciprocal σ (n+1) z - b.eval z = _ at ez
    have hv : reciprocal σ n z = reciprocal σ (n+1) z * (1 - σ n*z) := by
      simp only [reciprocal,fsucc,eval_mul,eval_sub,eval_C,eval_one,eval_X]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    unfold p
    rw [hv,eval_sub,eval_mul,eval_mul,eval_C,eval_X,← mul_assoc,← ez]
    ring
  change h σ n (k+1) = _ at e
  unfold p b at e
  rw [coeff_sub,coeff_mul_X,coeff_C_mul,coeff_trunc,coeff_trunc,
    ite_eq_left (by omega),ite_eq_left (by omega)] at e
  rw [e,sub_add_cancel]

/-- The diagonal-move formula includes the discarded column j = H+1. -/
theorem iterate_formula (n : ℕ) (i : Fin (H+1)) (hi : i.val ≤ n) :
    (A H σ ^ n) i 0 = C (h σ (i.val+1) (n-i.val)) * X^(n-i.val) := by
  induction n generalizing i with
  | zero =>
    rw [above σ 0 i (by omega),ite_eq_left (by omega)]
    simp
  | succ n ih =>
    by_cases eq : i.val = n+1
    · rw [above σ _ _ (by omega),ite_eq_left eq,eq,Nat.sub_self,hzero,map_one,pow_zero,mul_one]
    rw [pow_succ',Arow,ih i (by omega),
      show n+1-i.val = n-i.val+1 by omega,hsucc,map_add,map_mul,pow_succ]
    split
    next h0 =>
      rw [h0,empty,map_zero]
      ring
    next h0 =>
      rw [ih _ (by simp;omega)]
      simp only [show i.val-1+1 = i.val by omega,
        show n-(i.val-1) = n-i.val+1 by omega,pow_succ]
      ring

theorem basis_formula (i j : Fin (H+1)) (hi : i ≤ j) :
    basis H σ i j = C (h σ (i.val+1) (j.val-i.val)) * X^(j.val-i.val) :=
  iterate_formula σ _ i hi

theorem split_factors (n D : ℕ) (hn : n ≤ D) :
    ∃ p : ℂ[X], p.natDegree ≤ D-n ∧ factors σ D = factors σ n * p := by
  induction D,hn using Nat.le_induction with
  | base => exact ⟨1,by simp,by simp⟩
  | succ D hn ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨p*(1-C (σ D)*X),?_,by rw [fsucc,ep,mul_assoc]⟩
    have ht : (1-C (σ D)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) (natDegree_mul_le.trans (by simp))
    exact natDegree_mul_le.trans ((Nat.add_le_add hp ht).trans (by omega))

/-- Vanishing of the nonconstant coefficients of the complete product
below L forces the near end of the last column to vanish. -/
def flat (D L : ℕ) : Prop :=
  ∀ k < L, (factors σ D).coeff k = (1:ℂ[X]).coeff k

theorem omitted {D n : ℕ} (hf : flat σ D L) (hn : n ≤ D)
    (hk : D-n+1 < L) : h σ n (D-n+1) = 0 := by
  obtain ⟨p,hp,e⟩ := split_factors σ n D hn
  obtain ⟨a,ha,ea⟩ := (vanish (n := L) ((factors σ D).differentiable.analyticAt 0)
    ((1:ℂ[X]).differentiable.analyticAt 0)).mp (by
      intro k hk'
      rw [poly_coeff,poly_coeff]
      exact hf k hk')
  have ex : h σ n (D-n+1) = p.coeff (D-n+1) := by
    rw [h,← poly_coeff]
    apply (vanish (n := L) (hol σ n) (p.differentiable.analyticAt 0)).mpr _ _ hk
    refine ⟨fun z => -(a z * reciprocal σ n z),(ha.mul (hol σ n)).neg,?_⟩
    have hen := (factors σ n).continuous.continuousAt (x := 0)
    filter_upwards [ea,hen.eventually_ne (by simp : (factors σ n).eval 0 ≠ 0)] with z hz hne
    rw [e,eval_mul,eval_one] at hz
    change (factors σ n).eval z ≠ 0 at hne
    unfold reciprocal
    rw [mul_neg,← mul_assoc,← hz]
    field_simp
    ring
  exact ex.trans (coeff_eq_zero_of_natDegree_lt (by omega))

theorem defect_cancellation (hf : flat σ (H+1) L) (i j : Fin (H+1))
    (hi : H+1-i.val < L) : A H σ i j = W H σ i j := by
  rw [← sub_eq_zero,defect_col]
  split
  · have he := omitted σ hf (show i.val+1 ≤ H+1 by omega) (by omega)
    rw [show H+1-(i.val+1)+1 = H+1-i.val by omega] at he
    rw [iterate_formula σ _ i (by omega),he,map_zero,zero_mul]
  · rfl

/-- On a common disk, one bound controls both families of coefficients. -/
structure Control (D : ℕ) (R B : ℝ) : Prop where
  radius : 0 < R
  nz : ∀ n ≤ D, ∀ z ∈ closedBall (0:ℂ) R, (factors σ n).eval z ≠ 0
  direct : ∀ n ≤ D, ∀ z ∈ sphere (0:ℂ) R, ‖(factors σ n).eval z‖ ≤ B
  inverse : ∀ n ≤ D, ∀ z ∈ sphere (0:ℂ) R, ‖reciprocal σ n z‖ ≤ B

variable {σ} {R B : ℝ} {D : ℕ}

theorem Control.coefficients (c : Control σ D R B) (n : ℕ) (hn : n ≤ D) (k : ℕ) :
    ‖(factors σ n).coeff k‖ ≤ B/R^k ∧ ‖h σ n k‖ ≤ B/R^k := by
  constructor
  · rw [← poly_coeff]
    exact Correction.cauchy c.radius (factors σ n).differentiable.diffContOnCl (c.direct n hn) k
  · apply Correction.cauchy c.radius _ (c.inverse n hn) k
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (((factors σ n).differentiable z).inv
      (c.nz n hn z (closure_ball_subset_closedBall hz))).differentiableWithinAt

/-- In every column before the last, the inverse obeys the
Newton recurrence. -/
theorem inv_next (σ : ℕ → ℂ) (i j : Fin (H+1)) (hj : j.val < H) :
    inv (basis H σ) i ⟨j.val+1,by omega⟩ =
      (if i.val = 0 then 0 else inv (basis H σ) ⟨i.val-1,by omega⟩ j) -
        inv (basis H σ) i j * (C (σ j.val) * X) := by
  have e : (inv (basis H σ) * A H σ) i j = (J H * inv (basis H σ)) i j := by
    have a : (inv (basis H σ) * A H σ) i j = (inv (basis H σ) * W H σ) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      have eq := defect_col σ k j
      rw [ite_eq_right (by omega),sub_eq_zero] at eq
      rw [eq]
    rw [a,W,← mul_assoc,← mul_assoc,(inverse (basis_upper H σ)).2,one_mul]
  rw [A,mul_add,Matrix.add_apply,Matrix.mul_diagonal,shift_col,dite_eq_left hj,Jrow] at e
  exact eq_sub_of_add_eq (by rw [add_comm,e])

theorem high_zero (σ : ℕ → ℂ) (n : ℕ) : (factors σ n).coeff (n+1) = 0 := by
  obtain ⟨p,hp,he⟩ := split_factors σ 0 n (Nat.zero_le _)
  rw [he,show factors σ 0 = 1 by simp [factors],one_mul]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem fsucc_coeff (σ : ℕ → ℂ) (n k : ℕ) :
    (factors σ (n+1)).coeff (k+1) =
    (factors σ n).coeff (k+1) - (factors σ n).coeff k * σ n := by
  rw [fsucc,mul_sub,mul_one,← mul_assoc,coeff_sub,coeff_mul_X,coeff_mul_C]

theorem inverse_formula (σ : ℕ → ℂ) (i j : Fin (H+1)) (hi : i ≤ j) :
    inv (basis H σ) i j =
      C ((factors σ j.val).coeff (j.val-i.val)) * X^(j.val-i.val) := by
  induction j using Fin.induction generalizing i with
  | zero =>
    have e : i = 0 := le_antisymm hi (Fin.zero_le _)
    rw [e,(inverse_upper (basis_upper H σ)).2]
    simp [factors]
  | succ j ih =>
    by_cases e : i = j.succ
    · rw [e,(inverse_upper (basis_upper H σ)).2,Nat.sub_self,coeff_zero_eq_eval_zero,
        fzero,map_one,pow_zero,mul_one]
    have lt : i.val < j.succ.val := lt_of_le_of_ne hi (fun eq => e (Fin.ext eq))
    rw [Fin.val_succ] at lt
    have le : i ≤ j.castSucc := Nat.le_of_lt_succ lt
    have ee : j.succ = (⟨j.castSucc.val+1,by simp⟩ : Fin (H+1)) := rfl
    rw [ee,inv_next σ i j.castSucc j.isLt,ih i le]
    simp only [Fin.val_castSucc]
    rw [show j.val+1-i.val = j.val-i.val+1 by omega,
      fsucc_coeff,map_sub,map_mul]
    split
    next h0 =>
      rw [h0,Nat.sub_zero,high_zero,map_zero,pow_succ]
      ring
    next h0 =>
      rw [ih _ (show i.val-1 ≤ j.val from (Nat.sub_le _ _).trans le)]
      simp only [Fin.val_castSucc]
      rw [show j.val-(i.val-1) = j.val-i.val+1 by omega,pow_succ]
      ring

end TQ.Bands.Krylov
end
