module
public import MatchedCosts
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


def jointGain (n : ℕ) (v w : Space) (M a : ℝ) :=
  ∃ q ∈ (r.a n).state.family, ‖aeval (p n).a q‖ ≤ M ∧ ‖aeval (dualCut r p n) q‖ ≤ M ∧
    a ≤ pay r p n v (aeval (dualCut r p n) q w)

theorem combine_pair (n : ℕ) {v w : Space} {a b : ℝ} (hw : Inside (widthAt r p (n+1)) w)
    (ha : jointGain r p n (child r p n 0 v) (child r p n 0 w) M a)
    (hb : jointGain r p n (child r p n (p n).link.H v) (child r p n (p n).link.H w) M b) :
    jointGain r p (n+1) v w (M + θ (r.a n).state n)
      ((a+b)/2 - θ (r.a n).state n * price r p (n+1) v w) := by
  obtain ⟨f,hf,lf,ef,af⟩ := ha
  obtain ⟨g,hg,lg,eg,ag⟩ := hb
  have df := (r.a n).state.dvd _ hf
  have dg := (r.a n).state.dvd _ hg
  let U := partOp r p n 0 f + partOp r p n (p n).link.H g
  let q := Splitting.test (root f) (root g) (p n).link.d (p n).scale
  let S := aeval (dualCut r p (n+1)) q
  have h : ‖S-U‖ ≤ θ (r.a n).state n := (dual_split r p n hf hg).le
  have hu : ‖U‖ ≤ M := parts_norm r p n df dg ef eg
  let V := frontOp r p n 0 f + frontOp r p n (p n).link.H g
  let T := aeval (p (n+1)).a q
  have k : ‖T-V‖ ≤ θ (r.a n).state n := (primal_split r p n hf hg).le
  have kv : ‖V‖ ≤ M := front_norm r p n df dg lf lg
  have hq : q ∈ (r.a (n+1)).state.family := (family_grows r p n).2.2 _ hf _ hg
  refine ⟨q,hq,?_,?_,?_⟩
  · change ‖T‖ ≤ _
    linarith [norm_sub_norm_le T V]
  · change ‖S‖ ≤ _
    linarith [norm_sub_norm_le S U]
  have hp : Paired V U := (paired_part r p n 0 df).add (paired_part r p n _ dg)
  have hs : Paired T S := (paired_cut r p (n+1)).poly (acts_inside r p (n+1))
    (dual_inside r p (n+1)) ((r.a (n+1)).state.dvd q hq)
  have he : pay r p (n+1) v (U w) ≤ pay r p (n+1) v (S w) +
      θ (r.a n).state n * price r p (n+1) v w := by
    have ht := price_test r p (n+1) v w hw (hp.sub hs)
      (by rwa [norm_sub_rev] : ‖V-T‖ ≤ θ (r.a n).state n) (by rwa [norm_sub_rev])
    simp only [pay,sub_apply,BoundedContinuousFunction.sub_apply,mul_sub,Finset.sum_sub_distrib,
      Complex.sub_re,mul_sub] at ht
    unfold pay
    linarith
  have avg := Joined.average r p (parts_join r p n df dg w) v
  change pay r p (n+1) v (U w) = _ at avg
  rw [avg] at he
  change _ ≤ pay r p (n+1) v (S w)
  linarith

theorem joint_leaf (n : ℕ) {v w : Space} (hv : Inside (widthAt r p (n+1)) v)
    (hw : Inside (widthAt r p (n+1)) w)
    (had : (⇑v,⇑w) ∈ admissible (Finset.range (p n).link.d)
      (finalBlock (p n).link.H (p n).link.d) (lowerLevel n) (upperLevel n)) :
    jointGain r p (n+1) v w 1 (rate (n+1) * (p n).μ) := by
  obtain ⟨q,hq,_,he⟩ := (p n).separate _ had
  have hf := (family_grows r p n).2.1 hq
  refine ⟨q,hf,leaf_front r p n hq,leaf_bound r p n hq,?_⟩
  have h := (paired_cut r p (n+1)).poly (acts_inside r p (n+1))
    (dual_inside r p (n+1)) ((r.a (n+1)).state.dvd q hf)
  rw [pay,← h.exchange hv hw]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  refine he.trans (le_of_eq (congrArg Complex.re ?_))
  unfold bilinear
  rw [tsum_eq_sum (s := Finset.range (widthAt r p (n+1))) (fun i hi => by
    change _ * w i = 0
    rw [hw i (le_of_not_gt (mt Finset.mem_range.mpr hi)),mul_zero])]
  exact Finset.sum_congr rfl fun i hi => congrArg (· * w i)
    (cut_polynomial r p (n+1) q v i (Finset.mem_range.mp hi)).symm

theorem jointGain_reduce {n : ℕ} {v w : Space} {a b : ℝ}
    (h : jointGain r p n v w M a) (le : M ≤ D) (lo : b ≤ a) : jointGain r p n v w D b := by
  obtain ⟨q,hq,hk,he,hf⟩ := h
  exact ⟨q,hq,hk.trans le,he.trans le,lo.trans hf⟩

theorem jointGain_induction (n : ℕ) (a : ℝ) (ha : 0 < a)
    (loss : ℕ → Space → Space → ℝ)
    (P : Space → Prop) (stable : ∀ j k v, P v → P (child r p j k v))
    (leaf : ∀ v w, Inside (widthAt r p n) v → Inside (widthAt r p n) w → P v →
      jointGain r p n v w 1 (a * (1 - loss n v w)))
    (avg : ∀ j ≥ n, ∀ v w,
      (loss j (child r p j 0 v) (child r p j 0 w) +
        loss j (child r p j (p j).link.H v) (child r p j (p j).link.H w))/2 ≤ loss (j+1) v w)
    {m : ℕ} (hm : n ≤ m) {v w : Space}
    (hv : Inside (widthAt r p m) v) (hw : Inside (widthAt r p m) w) (hP : P v) :
    jointGain r p m v w (1 + (reserve r n - reserve r m))
      (a * (1-loss m v w) - (reserve r n - reserve r m)*price r p m v w) := by
  induction m, hm using Nat.le_induction generalizing v w with
  | base => simpa using leaf v w hv hw hP
  | succ j hj ih =>
    have test := combine_pair r p j hw (ih (child_in r p j 0 v) (child_in r p j 0 w) (stable _ _ _ hP))
      (ih (child_in r p j (p j).link.H v) (child_in r p j (p j).link.H w) (stable _ _ _ hP))
    have anti : Antitone (reserve r) := antitone_nat_of_succ_le (reserve_decreases r p)
    have h := reserve_step r p j
    refine jointGain_reduce r p test (by linarith) ?_
    have h₁ := mul_le_mul_of_nonneg_left (avg j hj v w) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (price_children r p j v w) (sub_nonneg.mpr (anti hj))
    have h₃ := mul_le_mul_of_nonneg_right h (price_nonneg r p (j+1) v w)
    linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
