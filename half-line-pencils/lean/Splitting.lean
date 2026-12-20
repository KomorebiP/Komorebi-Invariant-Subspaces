module
public import Endpoint
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Splitting
open Polynomial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
  {C D ε M : ℝ} {x y u v : A}

/-- A common bound and a first-order perturbation estimate. The constants
below are independent of both the algebra and its dimension. -/
structure Control (C ε : ℝ) (x y : A) : Prop where
  left : ‖x‖ ≤ C
  right : ‖y‖ ≤ C
  gap : ‖x-y‖ ≤ C*ε

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem Control.nonneg (h : Control C ε x y) : 0 ≤ C := (norm_nonneg _).trans h.left

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem Control.add (h : Control C ε x y) (k : Control D ε u v) :
    Control (C+D) ε (x+u) (y+v) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left k.left),
    (norm_add_le _ _).trans (add_le_add h.right k.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.gap k.gap)

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem Control.sub (h : Control C ε x y) (k : Control D ε u v) :
    Control (C+D) ε (x-u) (y-v) := by
  have hn : Control D ε (-u) (-v) := by
    exact ⟨by simpa using k.left,by simpa using k.right,
      by rw [neg_sub_neg,norm_sub_rev];exact k.gap⟩
  simpa only [sub_eq_add_neg] using h.add hn

omit [NormOneClass A] in
theorem Control.scale (h : Control C ε x y) (a : ℂ) :
    Control (‖a‖*C) ε (a • x) (a • y) := by
  constructor
  · rw [norm_smul]; gcongr;exact h.left
  · rw [norm_smul]; gcongr;exact h.right
  · rw [← smul_sub,norm_smul,mul_assoc];gcongr;exact h.gap

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem Control.mul (h : Control C ε x y) (k : Control D ε u v) :
    Control (2*C*D) ε (x*u) (y*v) := by
  have le : C*D ≤ 2*C*D := by linarith [mul_nonneg h.nonneg k.nonneg]
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul h.left k.left (norm_nonneg _) h.nonneg).trans le),
    (norm_mul_le _ _).trans ((mul_le_mul h.right k.right (norm_nonneg _) h.nonneg).trans le),?_⟩
  have eq : x*u-y*v = (x-y)*u + y*(u-v) := by rw [sub_mul,mul_sub];abel
  rw [eq]
  calc
    _ ≤ ‖(x-y)*u‖ + ‖y*(u-v)‖ := norm_add_le _ _
    _ ≤ (C*ε)*D+C*(D*ε) :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul h.gap k.left
        (norm_nonneg _) ((norm_nonneg _).trans h.gap)))
        ((norm_mul_le _ _).trans (mul_le_mul h.right k.gap (norm_nonneg _) h.nonneg))
    _ = _ := by ring

omit [NormedAlgebra ℂ A] in
theorem Control.pow (h : Control C ε x y) (he : 0 ≤ ε) (n : ℕ) :
    Control ((2*C)^n) ε (x^n) (y^n) := by
  induction n with
  | zero => exact ⟨by simp,by simp,by simp [he]⟩
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ']
    exact h.mul ih

def size (p : ℂ[X]) (M : ℝ) := ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖ * (2*M)^i

theorem Control.poly (h : Control M ε x y) (he : 0 ≤ ε) (p : ℂ[X]) :
    Control (size p M) ε (aeval x p) (aeval y p) := by
  rw [size,aeval_eq_sum_range,aeval_eq_sum_range]
  induction Finset.range (p.natDegree+1) using Finset.induction_on with
  | empty => exact ⟨by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((h.pow he i).scale (p.coeff i)).add ih

/-- Split two old terms X²p and X²q into the selected blocks.
The degree d may be chosen after the perturbation tolerance. -/
def formula (p q : ℂ[X]) (x u : A) :=
  (1/2:ℂ) • ((u*u-x*u) * aeval x p + (u*u+x*u) * aeval x q)

def test (p q : ℂ[X]) (d : ℕ) (r : ℂ) : ℂ[X] :=
  let y := r • (X:ℂ[X])^d
  (1/2:ℂ) • ((y*y-X*y)*p+(y*y+X*y)*q)

theorem scale_dvd (a : ℂ) {p q : ℂ[X]} (h : p ∣ q) : p ∣ a • q := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨a • r, by rw [mul_smul_comm]⟩

theorem divisible (p q : ℂ[X]) {d : ℕ} (hd : 0 < d) (r : ℂ) :
    (X:ℂ[X])^2 ∣ test p q d r := by
  let y := r • (X:ℂ[X])^d
  have hy : X ∣ y := scale_dvd _ (dvd_pow_self _ hd.ne')
  have h₁ : X^2 ∣ y*y := by rw [sq]; exact mul_dvd_mul hy hy
  have h₂ : X^2 ∣ X*y := by rw [sq]; exact mul_dvd_mul_left _ hy
  exact scale_dvd _ (dvd_add (dvd_mul_of_dvd_left (dvd_sub h₁ h₂) p)
    (dvd_mul_of_dvd_left (dvd_add h₁ h₂) q))

omit [NormOneClass A] in
theorem evaluate (p q : ℂ[X]) (d : ℕ) (r : ℂ) (x : A) :
    aeval x (test p q d r) = formula p q x (r • x^d) := by
  simp only [test,formula,map_smul,map_add,map_sub,map_mul,map_pow,aeval_X]

omit [NormOneClass A] in
theorem ideal (p q : ℂ[X]) (x L R : A)
    (cl : Commute x L) (cr : Commute x R)
    (hl : L*L = L) (hr : R*R = R) (z : L*R = 0) (z' : R*L = 0) :
    formula p q x ((R-L)*x) = L * aeval x (X^2*p) + R * aeval x (X^2*q) := by
  let S := R-L
  have sc : x*S = S*x := by dsimp [S];rw [mul_sub,sub_mul,cr.eq,cl.eq]
  have ss : S*S = R+L := by
    dsimp [S]
    rw [sub_mul,mul_sub,mul_sub,hr,hl,z,z']
    abel
  have first : S*x*(S*x) = (R+L)*x^2 := by
    rw [← mul_assoc,mul_assoc S x S,sc,← mul_assoc,ss,mul_assoc,sq]
  have second : x*(S*x) = S*x^2 := by rw [← mul_assoc,sc,mul_assoc,sq]
  have a : S*x*(S*x)-x*(S*x) = L*x^2+L*x^2 := by
    rw [first,second,add_mul,show S=R-L from rfl,sub_mul];abel
  have b : S*x*(S*x)+x*(S*x) = R*x^2+R*x^2 := by
    rw [first,second,add_mul,show S=R-L from rfl,sub_mul];abel
  have half (t : A) : (1/2:ℂ) • (t+t) = t := by
    rw [← two_smul ℂ t,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
  change formula p q x (S*x) = _
  rw [formula,a,b,add_mul,add_mul,smul_add,half,half,map_mul,map_mul,map_pow,aeval_X,
    mul_assoc,mul_assoc]

def constant (p q : ℂ[X]) (M : ℝ) :=
  let v := 2*M*M + 2*M*M
  ‖(1/2:ℂ)‖ * (2*v*size p M + 2*v*size q M)

theorem estimate (p q : ℂ[X]) (hx : Control M ε x y) (hu : Control M ε u v)
    (he : 0 ≤ ε) : ‖formula p q x u - formula p q y v‖ ≤ constant p q M * ε :=
  (((((hu.mul hu).sub (hx.mul hu)).mul (hx.poly he p)).add
    (((hu.mul hu).add (hx.mul hu)).mul (hx.poly he q))).scale (1/2:ℂ)).gap

def delta (p q : ℂ[X]) (M θ : ℝ) := θ / (|constant p q (M+1)|+1)

theorem small (p q : ℂ[X]) {θ : ℝ} (ht : 0 < θ) : 0 < delta p q M θ := by
  unfold delta
  positivity

theorem split (p q : ℂ[X]) {θ : ℝ} (_ht : 0 < θ) (S a L R : A)
    (cl : Commute a L) (cr : Commute a R)
    (hl : L*L = L) (hr : R*R = R) (z : L*R = 0) (z' : R*L = 0)
    (d : ℕ) (r : ℂ) (ha : ‖a‖ ≤ M) (hb : ‖(R-L)*a‖ ≤ M)
    (he : 0 < ε) (h₁ : ε ≤ 1) (h₂ : ε ≤ delta p q M θ)
    (hs : ‖S-a‖ ≤ ε) (hy : ‖r • S^d - (R-L)*a‖ ≤ ε) :
    ‖aeval S (test p q d r) - (L * aeval a (X^2*p) + R * aeval a (X^2*q))‖ < θ := by
  have hM := (norm_nonneg _).trans ha
  have ctl (x y : A) (h : ‖x-y‖ ≤ ε) (b : ‖y‖ ≤ M) : Control (M+1) ε x y := by
    refine ⟨?_,by linarith,?_⟩
    · linarith [norm_sub_norm_le x y]
    · linarith [mul_nonneg hM he.le]
  rw [evaluate,← ideal p q a L R cl cr hl hr z z']
  refine lt_of_le_of_lt (estimate p q (ctl _ _ hs ha) (ctl _ _ hy hb) he.le) ?_
  have le := (le_div_iff₀ (by positivity : 0 < |constant p q (M+1)| + 1)).mp h₂
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (constant p q (M+1))) he.le]

omit [NormedAlgebra ℂ A] in
/-- The uniform power bound used in Section 4. The threshold for
perturbing a compression depends only on its common bound M, one
exponent k and the target rate r. -/
theorem powers {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 0 < k)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (h : ‖y^k‖ ≤ r^k/2)
    (he : 0 ≤ ε) (hε : (2*(M+1))^k*ε ≤ r^k/2) (hxy : ‖x-y‖ ≤ ε) (n : ℕ) :
    ‖x^n‖ ≤ (1+M/r)^k * r^n := by
  have hm := (norm_nonneg _).trans hx
  have hc : Control (M+1) ε x y := ⟨by linarith,by linarith,by linarith [mul_nonneg hm he]⟩
  have hpow : ‖x^k‖ ≤ r^k := by
    linarith [(hc.pow he k).gap,norm_sub_norm_le (x^k) (y^k)]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < k
    · refine (norm_pow_le _ _).trans ?_
      have hs : ‖x‖ ≤ (1+M/r)*r := by
        rw [add_mul,one_mul,div_mul_cancel₀ _ hr.ne']
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) hs n).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) e.le) (by positivity)
    · have eq := Nat.sub_add_cancel (le_of_not_gt e)
      have aux := mul_le_mul (ih (n-k) (by omega)) hpow (norm_nonneg _) (by positivity)
      rw [mul_assoc,← pow_add,eq] at aux
      have hh := (norm_mul_le _ _).trans aux
      rwa [← pow_add,eq] at hh

end Splitting
end TQ
end
