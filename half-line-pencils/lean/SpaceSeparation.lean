module
public import AveragingError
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


theorem space_tests (hzero : 0 ∈ (r.a 0).state.family) (h : Spatial X Y B)
    (x : E) (hx : x ≠ 0) (y : F) (hy : y ≠ 0) :
    ∃ (q : ℕ → ℂ[X]) (d : ℝ), 0 < d ∧
      (∀ n, q n ∈ (r.a n).state.family ∧ ((duoStage r p n).poly (q n)).Bound 2) ∧
      ∀ᶠ n in atTop, d ≤ (B (X.lift ((duoStage r p n).poly (q n)) (X.lift (mean r p n) x)) y).re := by
  have fx : X.read x ≠ 0 := fun e => hx (X.inj (e.trans (map_zero X.read).symm))
  have fy : Y.read y ≠ 0 := fun e => hy (Y.inj (e.trans (map_zero Y.read).symm))
  obtain ⟨d,hd,good⟩ := joint_payoff r p hzero
    (fun n => grid_in r p n (X.read x)) (fun n => grid_in r p n (Y.read y))
    (sum_witness r p (X.sum x) fx) (sum_witness r p (Y.sum y) fy)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (price_realized r p h x y)
  obtain ⟨m,hm⟩ := eventually_atTop.1 good
  have chooseq (n : ℕ) : ∃ q ∈ (r.a n).state.family, ((duoStage r p n).poly q).Bound 2 ∧
      (m ≤ n → d ≤ (B (X.lift ((duoStage r p n).poly q) (X.lift (mean r p n) x)) y).re) := by
    by_cases hn : m ≤ n
    · obtain ⟨q,hq,ha,hb,he⟩ := hm n hn
      refine ⟨q,hq,stage_bound r p n hq ha hb,fun _ => ?_⟩
      rw [stage_pay r p h x y n ((r.a n).state.dvd q hq)]
      exact he
    have he := family_later r p (Nat.zero_le n) hzero
    exact ⟨0,he,stage_bound r p n he (by simp) (by simp),fun h' => (hn h').elim⟩
  choose q hq hu hk using chooseq
  exact ⟨q,d,hd,fun n => ⟨hq n,hu n⟩,eventually_atTop.2 ⟨m,hk⟩⟩

theorem separates_space (hzero : 0 ∈ (r.a 0).state.family) (h : Spatial X Y B)
    (T : Duo) (ht : Tendsto (direct r p) atTop (𝓝 T.A))
    (hr : Tendsto (reverseOp r p) atTop (𝓝 T.B)) :
    Pairing.Separates B (X.lift T) := by
  intro x hx y hy
  obtain ⟨q,d,hd,hq,hp⟩ := space_tests r p hzero h x hx y hy
  let S := fun n => (duoStage r p n).poly (q n)
  have lim := h.convergence (fun n => residue_bound r p n (hq n).2)
    (residue_vanish r p q (fun n => (hq n).2)) x y
  have small := ((reserve_limit r).mul_const ‖x‖).mul_const ‖y‖
  rw [zero_mul,zero_mul] at small
  obtain ⟨n,he,hc,hb⟩ := (hp.and ((Metric.tendsto_nhds.mp lim (d/3) (by positivity)).and
    (small.eventually_lt_const (show 0 < d/3 by positivity)))).exists
  have gap : ‖aeval (X.lift T) (q n) - X.lift (S n)‖ ≤ reserve r n := by
    rw [← Duo.lift_poly]
    apply X.lift_gap
    · rw [Duo.poly_A,show (S n).A = _ from Duo.poly_A _ _]
      exact direct_transport r p ht (hq n).1
    · rw [Duo.poly_B,show (S n).B = _ from Duo.poly_B _ _]
      exact reverse_transport r p hr (hq n).1
  have g := (Complex.re_le_norm _).trans ((h.holder
    ((X.lift (S n) - aeval (X.lift T) (q n)) x) y).trans (mul_le_mul_of_nonneg_right
      (((X.lift (S n) - aeval (X.lift T) (q n)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (by rwa [norm_sub_rev] :
          ‖X.lift (S n) - aeval (X.lift T) (q n)‖ ≤ reserve r n) (norm_nonneg _))) (norm_nonneg _)))
  rw [sub_apply,map_sub,LinearMap.sub_apply,Complex.sub_re] at g
  rw [dist_zero_right] at hc
  have low := (neg_le_abs _).trans (Complex.abs_re_le_norm (B (X.lift (residue r p n (S n)) x) y))
  change ‖B (X.lift (residue r p n (S n)) x) y‖ < d/3 at hc
  have key := low.trans_lt hc
  rw [residue,X.lift_diff,X.lift_times,sub_apply,mul_apply_eq_comp,map_sub,
    LinearMap.sub_apply,Complex.sub_re] at key
  have pos : 0 < (B (aeval (X.lift T) (q n) x) y).re := by
    change d ≤ (B (X.lift (S n) (X.lift (mean r p n) x)) y).re at he
    linarith
  have dvd : Polynomial.X ∣ q n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((r.a n).state.dvd _ (hq n).1)
  obtain ⟨f,eq⟩ := dvd
  refine ⟨f,?_⟩
  change 0 < (B (aeval (X.lift T) f (X.lift T x)) y).re
  rwa [eq,mul_comm,map_mul,aeval_X,mul_apply_eq_comp] at pos

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
