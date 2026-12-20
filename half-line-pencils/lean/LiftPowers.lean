module
public import LebesgueLimits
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

theorem Paired.mul {A B C D : Op Space} (h : Paired A B) (g : Paired C D)
    (hb : ∀ y, Inside d (B y)) (hc : ∀ y, Inside d (C y)) : Paired (A*C) (D*B) := by
  intro i j
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  change atRow i (A (C (atom j))) = atRow j (D (B (atom i)))
  rw [finite_expand (hc _),finite_expand (hb _),map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change C (atom j) k * A (atom k) i = B (atom i) k * D (atom k) j
  rw [h i k,← g k j,mul_comm]

theorem pow_inside {A : Op Space} (ha : ∀ y, Inside d (A y)) {k : ℕ} (hk : 0 < k) (x : Space) :
    Inside d ((A^k) x) := by
  cases k with
  | zero => omega
  | succ k => rw [pow_succ',mul_apply_eq_comp];exact ha _

theorem Paired.pow {A B : Op Space} (h : Paired A B)
    (ha : ∀ y, Inside d (A y)) (hb : ∀ y, Inside d (B y))
    {k : ℕ} (hk : 0 < k) : Paired (A^k) (B^k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one,pow_one];exact h
  | succ k hk ih =>
    rw [pow_succ' A,pow_succ B]
    exact h.mul ih hb (pow_inside ha hk)

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem advance_pow (n : ℕ) (A : Op Space) (ha : ∀ y, Inside (widthAt r p n) (A y))
    {k : ℕ} (hk : 0 < k) :
    (advance r p n A)^k = advance r p n (A^k) := by
  let d := (p n).link.d
  have hd : widthAt r p n < d := (p n).link.step.data.larger
  have hp : 0 < d := (p n).link.c.pos.trans hd
  have hi (x) : Inside d (A x) := fun i h => ha x i (hd.le.trans h)
  obtain ⟨l,he⟩ := next_blocks r p n
  change widthAt r p (n+1) = l*d at he
  have hc (x : Space) (i : ℕ) (h : i < widthAt r p (n+1)) :
      chunk d (chop (widthAt r p (n+1)) x) (i/d) = chunk d x (i/d) := by
    rw [he,box_iff hp] at h
    have le := Nat.mul_le_mul_right d h
    rw [Nat.succ_mul] at le
    ext j
    rw [chunk_at,chunk_at,chop_at]
    split
    · rw [ite_eq_left (by rw [he]; omega : i/d*d+j < widthAt r p (n+1))]
    · rfl
  have e (j : ℕ) (hj : 0 < j) :
      (advance r p n A)^j = chop (widthAt r p (n+1)) * (repeatOp d A)^j := by
    induction j, hj using Nat.le_induction with
    | base => rw [pow_one,pow_one];rfl
    | succ j _ ih =>
      rw [pow_succ',pow_succ' (repeatOp d A),ih]
      ext x i
      change chop (widthAt r p (n+1)) (repeatOp d A (chop (widthAt r p (n+1)) ((repeatOp d A ^ j) x))) i =
        chop (widthAt r p (n+1)) (repeatOp d A ((repeatOp d A ^ j) x)) i
      rw [chop_at,chop_at]
      split
      next h => rw [repeat_at,repeat_at,hc _ i h]
      · rfl
  rw [e k hk,repeat_pow hp hi]
  rfl

theorem tower_pow {n m k : ℕ} (h : n ≤ m) (hk : 0 < k)
    {A : Op Space} (ha : ∀ y, Inside (widthAt r p n) (A y)) :
    tower r p n A m ^ k = tower r p n (A^k) m := by
  induction m, h using Nat.le_induction with
  | base => rw [base,base]
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p h,advance_pow r p m _ (tower_inside r p h ha) hk,ih]

theorem power_on_steps {n m : ℕ} (h : n ≤ m) {A B : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) (hp : Paired A B) (k : ℕ)
    (f : spanSteps r p) {x : Space} (hx : Inside (widthAt r p m) x)
    (e : f.val = stepFunction r p m x) :
    ∃ y : spanSteps r p, (continuousLift r p n A ha ^ k) (intoOne r p f) = intoOne r p y ∧
      y.val = stepFunction r p m ((tower r p n A m ^ k) x) ∧
      Inside (widthAt r p m) ((tower r p n A m ^ k) x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact ⟨f,rfl,e,hx⟩
  | succ k ih =>
    obtain ⟨y,hy,ey,hi⟩ := ih
    rw [pow_succ',pow_succ',mul_apply_eq_comp,hy,lift_eq r p n A ha hp,mul_apply_eq_comp]
    refine ⟨_,rfl,?_,tower_inside r p h ha _⟩
    change act r p n A y.val = _
    rw [ey,act_coord r p n A ha h hi]

theorem lift_power {n k : ℕ} {A B : Op Space} (ha : ∀ y, Inside (widthAt r p n) (A y))
    (hb : ∀ y, Inside (widthAt r p n) (B y)) (hp : Paired A B) (hk : 0 < k) :
    ‖continuousLift r p n A ha ^ k‖ ≤ ‖B^k‖ := by
  apply op_bound r p _ (norm_nonneg _)
  intro f
  obtain ⟨m,hm⟩ := (show Dyadic r p f.val from f.property)
  obtain ⟨x,hx,e⟩ := SimpleAt.later r p hm (le_max_right n m)
  have hn := le_max_left n m
  obtain ⟨y,hy,ey,_⟩ := power_on_steps r p hn ha hp k f hx e.symm
  rw [hy,into_norm,into_norm,ey,← e,tower_pow r p hn hk ha]
  exact paired_mass r p (paired_tower r p hn (hp.pow ha hb hk)) (tower_norm r p hn _) hx

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
