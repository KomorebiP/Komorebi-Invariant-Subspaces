module
public import CutTranspose
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H : ℕ} {σ : ℕ → ℂ}


/-- One cost for both endpoint orientations of a polynomial in t. -/
def joint (d : ℕ) (t : Op Space) (f : ℂ[X]) :=
  max (evaluated t f) (evaluated (flip d t) f)

def Tails (L H : ℕ) (σ : ℕ → ℂ) (ε : ℝ) (d : ℕ) (t : Op Space) : Prop :=
  let w := joint d t
  ∃ b v : ℝ, b*v < ε ∧ v < ε ∧
    Both (fun i j => w (basis H σ i j)) b ∧
    Both (fun i j => w (inv (basis H σ) i j)) b ∧
    Both (fun i j => if i.val = 0 ∧ L ≤ j.val then w (basis H σ i j) else 0) v ∧
    Both (fun i j => if i.val ≤ L ∧ j.val = H then w (inv (basis H σ) i j) else 0) v ∧
    Both (fun i j => w (A H σ i j - W H σ i j)) v

theorem joint_evaluation {R M : ℝ} (hr : 0 < R) (hm : 0 < M) (c : Cut)
    (hρ : 0 < ρ) (small : ρ ≤ R/(8*M)) {d : ℕ} (hd : c.m < d)
    (hp : ∀ n : ℕ, let a := (c.basis hρ).step c.m
                   ‖a^n‖ ≤ M*(R/8)^n ∧ ‖flip d a ^ n‖ ≤ M*(R/8)^n) :
    Evaluation (joint d ((c.basis hρ).step d)) R M := by
  have front := evaluate_near hr hm (fun n => (hp n).1) ((c.sup_change hρ hd).trans small)
  have back := evaluate_near hr hm (fun n => (hp n).2) ((c.dual_change hρ hd).trans small)
  refine ⟨?_,hm.le,fun a k => max_le (front.bound a k) (back.bound a k)⟩
  rw [joint,front.zero,back.zero,max_self]

/-- Choose the diagonal before the cut, its dimension or the tolerance
for the last-coordinate bridge. The bound holds at every larger d. -/
theorem prepare (o : Old Ω) (hδ : 0 < δ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ L : ℕ in atTop, ∃ H σ, Diagonal δ (min τ (1/L)) L H σ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ (c : Cut), c.P = o.P → c.U = o.U →
      c.massAt = mass o.l o.p 0 → ∀ {ρ : ℝ} (hρ : 0 < ρ), ρ ≤ r →
      ∀ {d : ℕ}, c.m < d → Tails L H σ ε d ((c.basis hρ).step d) := by
  obtain ⟨M,hM,hm⟩ := old_bound o (by positivity : 0 < δ/2/8)
  filter_upwards [tail_threshold hε (Real.exp 27) M,eventually_ge_atTop 3] with L tail hL
  obtain ⟨N,s,hs⟩ := choose_diagonal hδ (lt_min hτ (by positivity)) hL (min_le_right _ _)
  refine ⟨N,s,hs,(δ/2)/(8*M),by positivity,?_⟩
  intro c hP hU he ρ hρ h d hd
  exact tail N s (δ/2) _ (by have := hs.length;omega) hs.cancel hs.bound
    (joint_evaluation (by positivity) hM c hρ h hd (hm c hP hU he hρ hd.le))

/-- Simultaneous choice of the actual stage and both endpoint bounds.
All sufficiently late old cuts and then all sufficiently large new
block lengths are allowed. -/
theorem with_tails (hΩ : Differentiable ℂ Ω) (o : Old Ω) (hβ : 0 < β)
    (hε : 0 < ε) (hτ : 0 < τ) (hξ : 0 < ξ) :
    ∀ᶠ L : ℕ in atTop, ∃ H σ, Diagonal (β/32) (min τ (1/L)) L H σ ∧
    ∀ J : ℕ, H ≤ J → ∀ w : ℕ → ℝ, (∀ i, 0 < w i) →
    (∀ᶠ i in atTop, w i = β) → ∀ κ : ℝ, 0 < κ → ∀ R : ℝ, 0 < R →
      let Z := coupling H β σ
      ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < ξ ∧ ρ*R < 1 ∧
      ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧
        c.P = o.P ∧ c.U = o.U ∧ c.massAt = mass o.l o.p 0 ∧
        ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
        ∀ᶠ d in atTop, Tails L H σ ε d ((c.basis hρ).step d) ∧
          ∀ start, Nonempty (Result Ω o (kernelPoly Z H) (maxOrder Z H) J
            w β κ ξ c ρ hρ η d start) := by
  filter_upwards [prepare o (by positivity : 0 < β/32) hε hτ] with l hl
  obtain ⟨N,s,diag,r,hr,ok⟩ := hl
  refine ⟨N,s,diag,?_⟩
  intro J hJ w hw ev κ hk R hR
  have npos : 0 < N := by have := diag.length;omega
  have hz := at_zero N β s
  obtain ⟨_,_,_,ρ,hρ,_,lt,rr,late⟩ := interpolate_step hΩ o
    (order_kernel (bounded_order (coupling N β s) N)) (constant_zero _ _)
    ((kernel_length _ _).trans hJ) hβ hw ev (kernel_slice hz npos) hk hξ
    (max R (1/r)) (by positivity)
  have cap : ρ ≤ r := by
    have h := (mul_le_mul_of_nonneg_left (le_max_right R (1/r)) hρ.le).trans rr.le
    rw [← mul_div_assoc,mul_one,div_le_one hr] at h
    exact h
  refine ⟨ρ,hρ,lt,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le) rr,?_⟩
  filter_upwards [late] with n hn
  obtain ⟨c,hm,hP,hU,he,next⟩ := hn
  refine ⟨c,hm,hP,hU,he,?_⟩
  intro η₀ h₀
  obtain ⟨η,hη,hsmall,hq,last₁⟩ := next η₀ h₀
  refine ⟨η,hη,hsmall,hq,?_⟩
  filter_upwards [last₁,eventually_gt_atTop c.m] with d hd bigger
  exact ⟨ok c hP hU he hρ cap bigger,hd⟩

end Krylov
end TQ.Bands
end
