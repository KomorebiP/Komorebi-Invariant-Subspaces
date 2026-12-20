module
public import DiagonalBounds
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands.Krylov
open TQ.Jet
set_option maxHeartbeats 600000

variable {E : Type*} [NormedRing E]
  {M r R : ℝ} {x t : E}

/-- Moving the seam between the two powers one position at a time
avoids a commutativity assumption on the perturbation. -/
theorem mixed_powers (hr : 0 < r) (hM : 0 < M)
    (hx : ∀ n : ℕ, ‖x^n‖ ≤ M*(r/2)^n) (ht : ‖t-x‖ ≤ r/(2*M))
    (n k : ℕ) : ‖x^k * t^n‖ ≤ M*(r/2)^k*r^n := by
  induction n generalizing k with
  | zero => simpa using hx k
  | succ n ih =>
    have hn : ‖t^n‖ ≤ M*r^n := by simpa using ih 0
    have e : x^k * t^(n+1) = x^(k+1) * t^n + x^k * (t-x) * t^n := by
      rw [pow_succ' t,pow_succ x,← add_mul,← mul_add,add_sub_cancel, mul_assoc]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (ih (k+1)) ((norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hx k) ht (norm_nonneg _) (by positivity)))
        hn (norm_nonneg _) (by positivity)))).trans_eq ?_)
    rw [pow_succ,pow_succ]
    field_simp
    ring

variable [NormedAlgebra ℂ E]

def evaluated (t : E) (p : ℂ[X]) : ℝ := ‖aeval t p‖

theorem evaluate_near (hr : 0 < R) (hM : 0 < M)
    (hx : ∀ n : ℕ, ‖x^n‖ ≤ M*(R/8)^n) (ht : ‖t-x‖ ≤ R/(8*M)) :
    Evaluation (evaluated t) R M := by
  have hp (n : ℕ) : ‖t^n‖ ≤ M*(R/4)^n := by
    have eq : R/4/2 = R/8 := by ring
    have he : R/4/(2*M) = R/(8*M) := by ring
    have h := mixed_powers (show 0 < R/4 by positivity) hM
      (x := x) (t := t) (by rw [eq];exact hx) (by rw [he];exact ht) n 0
    simpa using h
  refine ⟨by simp [evaluated],hM.le,?_⟩
  intro a k
  rw [evaluated,map_mul,aeval_C,map_pow,aeval_X,← Algebra.smul_def,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp k) (norm_nonneg _)

/-- Fix the length threshold before choosing a sufficiently small
perturbation of the padded operator. The dimension may vary. -/
theorem uniform_tails {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hr : 0 < R) (hM : 0 < M) :
    ∀ᶠ l : ℕ in atTop, ∀ (H : ℕ) (σ : ℕ → ℂ), l+l ≤ H →
      flat σ (H+1) l → Control σ (H+1) R B →
      ∀ {F : Type*} [NormedRing F] [NormedAlgebra ℂ F] (a u : F),
      (∀ n : ℕ, ‖a^n‖ ≤ M*(R/8)^n) → ‖u-a‖ ≤ R/(8*M) →
      ∃ b t : ℝ, b*t < ε ∧ t < ε ∧
        Both (fun i j => ‖aeval u (basis H σ i j)‖) b ∧
        Both (fun i j => ‖aeval u (inv (basis H σ) i j)‖) b ∧
        Both (fun i j => if i.val = 0 ∧ l ≤ j.val then ‖aeval u (basis H σ i j)‖ else 0) t ∧
        Both (fun i j => if i.val ≤ l ∧ j.val = H then ‖aeval u (inv (basis H σ) i j)‖ else 0) t ∧
        Both (fun i j => ‖aeval u (A H σ i j) - aeval u (W H σ i j)‖) t := by
  filter_upwards [tail_threshold hε B M] with l hl
  intro N s hN hf hc F _ _ a u ha hu
  simpa only [evaluated,map_sub] using
    hl N s R (evaluated u) hN hf hc (evaluate_near hr hM ha hu)

end TQ.Bands.Krylov
end
