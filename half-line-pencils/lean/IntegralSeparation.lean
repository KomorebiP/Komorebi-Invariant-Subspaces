module
public import IntegralSampling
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

def StableTests (X : Exact E) (T : Op E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ φ : E →L[ℂ] ℂ, φ ≠ 0 → Stable X φ →
    ∃ p : ℂ[X], 0 < (φ (orbitMap T (T x) p)).re

theorem stable_test (hzero : 0 ∈ (r.a 0).state.family) (S : ℕ → Duo) (T : Duo)
    (e : ∀ n q, q ∈ (r.a n).state.family →
      ‖aeval T.A q - aeval (S n).A q‖ ≤ reserve r n ∧
      ‖aeval T.B q - aeval (S n).B q‖ ≤ reserve r n)
    (van : ∀ q : ℕ → ℂ[X], (∀ n, ((S n).poly (q n)).Bound 2) →
      Vanishes (fun n => residue r p n ((S n).poly (q n))))
    (hits : ∀ x : E, x ≠ 0 → ∀ φ : E →L[ℂ] ℂ, φ ≠ 0 → Stable X φ → Hits r p X x φ S) :
    StableTests X (X.lift T) := by
  intro x hx φ hf h
  obtain ⟨d,hd,t⟩ := hits x hx φ hf h
  obtain ⟨m,hm⟩ := eventually_atTop.1 t
  have chooseq (n : ℕ) : ∃ q ∈ (r.a n).state.family, ((S n).poly q).Bound 2 ∧
      (m ≤ n → d ≤ (φ (X.lift ((S n).poly q) (X.lift (mean r p n) x))).re) := by
    by_cases hn : m ≤ n
    · obtain ⟨q,hq,hb,he⟩ := hm n hn
      exact ⟨q,hq,hb,fun _ => he⟩
    refine ⟨0,family_later r p (Nat.zero_le n) hzero,?_,fun k => (hn k).elim⟩
    rw [Duo.Bound,Duo.poly_A,Duo.poly_B]
    simp
  choose q hq hu hk using chooseq
  let U := fun n => (S n).poly (q n)
  have lim := h.vanish (fun n => residue_bound r p n (hu n)) (van q hu) x
  have small := ((reserve_limit r).mul_const ‖x‖).const_mul ‖φ‖
  rw [zero_mul,mul_zero] at small
  obtain ⟨n,hn,hc,hb⟩ := ((eventually_ge_atTop m).and
    ((Metric.tendsto_nhds.mp lim (d/3) (by positivity)).and
      (small.eventually_lt_const (show 0 < d/3 by positivity)))).exists
  let A := aeval (X.lift T) (q n)
  have gap : ‖X.lift (U n) - A‖ ≤ reserve r n := by
    unfold A U
    rw [norm_sub_rev,← Duo.lift_poly]
    apply X.lift_gap <;> simp only [Duo.poly_A,Duo.poly_B]
    · exact (e n (q n) (hq n)).1
    · exact (e n (q n) (hq n)).2
  have g := (Complex.re_le_norm _).trans ((φ.le_opNorm ((X.lift (U n) - A) x)).trans
    (mul_le_mul_of_nonneg_left (((X.lift (U n) - A).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right gap (norm_nonneg _))) (norm_nonneg _)))
  rw [sub_apply,map_sub,Complex.sub_re] at g
  rw [dist_zero_right] at hc
  have low := (neg_le_abs _).trans (Complex.abs_re_le_norm (φ (X.lift (residue r p n (U n)) x)))
  change ‖φ (X.lift (residue r p n (U n)) x)‖ < d/3 at hc
  have key := low.trans_lt hc
  rw [residue,X.lift_diff,X.lift_times,sub_apply,mul_apply_eq_comp,map_sub,Complex.sub_re] at key
  have he : d ≤ (φ (X.lift (U n) (X.lift (mean r p n) x))).re := hk n hn
  have pos : 0 < (φ (A x)).re := by linarith
  have dvd : Polynomial.X ∣ q n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((r.a n).state.dvd _ (hq n))
  obtain ⟨f,eq⟩ := dvd
  refine ⟨f,?_⟩
  change 0 < (φ (aeval (X.lift T) f (X.lift T x))).re
  unfold A at pos
  rwa [eq,mul_comm,map_mul,aeval_X,mul_apply_eq_comp] at pos

theorem stable_both (hzero : 0 ∈ (r.a 0).state.family)
    (T : Duo) (ht : Tendsto (direct r p) atTop (𝓝 T.A))
    (hr : Tendsto (reverseOp r p) atTop (𝓝 T.B)) :
    StableTests X (X.lift T) ∧ StableTests X (X.lift T.swap) :=
  ⟨stable_test r p hzero (duoStage r p) T
    (fun _ _ hq => ⟨direct_transport r p ht hq,reverse_transport r p hr hq⟩)
    (residue_vanish r p) (fun x hx φ hf h => (stable_hits r p hzero x hx φ hf h).1),
   stable_test r p hzero (fun n => (duoStage r p n).swap) T.swap
    (fun _ _ hq => ⟨reverse_transport r p hr hq,direct_transport r p ht hq⟩)
    (reverse_vanish r p) (fun x hx φ hf h => (stable_hits r p hzero x hx φ hf h).2)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
