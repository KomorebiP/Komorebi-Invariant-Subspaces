module
public import MatchedBox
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


def Witness (x : ℕ → Space) : Prop :=
  ∃ L : ℕ → Space → ℝ, (∀ j v, 0 ≤ L j v) ∧
    ∀ᶠ j in atTop, (∀ v,
      (L j (child r p j 0 v) + L j (child r p j (p j).link.H v))/2 ≤ L (j+1) v) ∧
      (∀ v, L (j+1) v < 1 →
        ⇑v ∈ visible (Finset.range (p j).link.d) (lowerLevel j) ∧
        ⇑v ∈ visible (finalBlock (p j).link.H (p j).link.d) (lowerLevel j)) ∧
      L j (x j) ≤ 1/8

theorem joint_payoff (hzero : 0 ∈ (r.a 0).state.family) {x y : ℕ → Space}
    (hx : ∀ j, Inside (widthAt r p j) (x j)) (hy : ∀ j, Inside (widthAt r p j) (y j))
    (vx : Witness r p x) (vy : Witness r p y)
    (hj : 0 ≤ M) (cost : ∀ j, price r p j (x j) (y j) ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, jointGain r p m (x m) (y m) 2 δ := by
  obtain ⟨L,hl,vl⟩ := vx
  obtain ⟨R,hr,vr⟩ := vy
  obtain ⟨i,hi⟩ := eventually_atTop.1 (vl.and vr)
  have lim := penalty_lim.mul_const M
  rw [zero_mul] at lim
  obtain ⟨n,hn,hc,hb,hs⟩ := ((eventually_ge_atTop i).and
    ((lim.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).and
      ((price_budget r p M hj).and (((reserve_limit r).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
        zero_lt_one)))).exists
  change reserve r (n+1) < 1 at hs
  let a := rate (n+1)*(p n).μ
  have ha : 0 < a := mul_pos (rate_pos _) (p n).positive
  let loss := fun j v w => L j v + R j w + penalty n * price r p j v w
  have avg (j) (h : n+1 ≤ j) (v w : Space) :
      (loss j (child r p j 0 v) (child r p j 0 w) +
        loss j (child r p j (p j).link.H v) (child r p j (p j).link.H w))/2 ≤ loss (j+1) v w := by
    have e := hi j (by omega)
    unfold loss
    linarith [e.1.1 v,e.2.1 w,mul_le_mul_of_nonneg_left (price_children r p j v w) (penalty_pos n).le]
  have leaf (v w : Space) (hv : Inside (widthAt r p (n+1)) v)
      (hw : Inside (widthAt r p (n+1)) w) (_ : True) :
      jointGain r p (n+1) v w 1 (a * (1-loss (n+1) v w)) := by
    by_cases h : loss (n+1) v w < 1
    · have e := hi n hn
      have l := hl (n+1) v
      have u := hr (n+1) w
      have k := mul_nonneg (penalty_pos n).le (price_nonneg r p (n+1) v w)
      unfold loss at h
      have ad := price_box r p n hv hw (by linarith) (e.1.2.1 v (by linarith)).1
        (e.2.2.1 w (by linarith)).2
      apply jointGain_reduce r p (joint_leaf r p n hv hw ad) le_rfl
      apply mul_le_of_le_one_right ha.le
      unfold loss
      linarith
    · refine ⟨0,family_later r p (Nat.zero_le _) hzero,by simp,by simp,?_⟩
      simpa [pay] using mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt h))
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have t := jointGain_induction r p (n+1) a ha loss (fun _ => True) (fun _ _ _ _ => trivial)
    leaf avg hm (hx m) (hy m) trivial
  have e := hi m (by omega)
  have hdef : loss m (x m) (y m) ≤ 1/2 := by
    unfold loss
    linarith [e.1.2.2,e.2.2.2,mul_le_mul_of_nonneg_left (cost m) (penalty_pos n).le]
  refine jointGain_reduce r p t (by linarith [reserve_pos r m]) ?_
  have cheap := (mul_le_mul_of_nonneg_right (sub_le_self (reserve r (n+1)) (reserve_pos r m).le)
    (price_nonneg r p m (x m) (y m))).trans
    ((mul_le_mul_of_nonneg_left (cost m) (reserve_pos r (n+1)).le).trans hb)
  change _ ≤ a/4 at cheap
  linarith [mul_le_mul_of_nonneg_left hdef ha.le]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
