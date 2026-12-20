module
public import SharpGaps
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


theorem tight_powers (n : ℕ) :
    let v := (p n).selection
    ‖direct r p n‖ ≤ v.M ∧ ‖reverseOp r p n‖ ≤ v.M ∧
    ‖direct r p n ^ v.k‖ ≤ rate n ^ v.k / 2 ∧
    ‖reverseOp r p n ^ v.k‖ ≤ rate n ^ v.k / 2 := by
  intro v
  have h := v.common (p n).link.c (p n).link.oldP (p n).link.oldU (p n).link.masses
    (p n).link.hρ le_rfl
  have ha := acts_inside r p n
  have hb := dual_inside r p n
  have hg := paired_cut r p n
  exact ⟨(lift_norm r p n _ ha hg).trans h.2.1,
    (lift_norm r p n _ hb hg.symm).trans h.1,
    (lift_power r p ha hb hg v.one).trans h.2.2.2,
    (lift_power r p hb ha hg.symm v.one).trans h.2.2.1⟩

theorem gap_powers {A B : Op OneSpace} {n i : ℕ} (hi : i ≤ n)
    (hb : ‖B‖ ≤ (p n).selection.M) (h : ‖A-B‖ ≤ (p n).selection.ξ) :
    let k := (p i).selection.k
    ‖A ^ k‖ ≤ ‖B ^ k‖ + (1/2:ℝ)^(n-i+2) * rate i ^ k := by
  intro k
  have hr := rate_pos i
  rcases subsingleton_or_nontrivial OneSpace with hs|hs
  · have e : A = B := by apply ContinuousLinearMap.ext;intro;exact Subsingleton.elim _ _
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have he := (p n).selection.poly.1
  have h₁ := (p n).selection.poly.2.2.1
  have hm := (p n).selection.pos
  have c : Splitting.Control ((p n).selection.M+1) (p n).selection.ξ A B := by
    exact ⟨by linarith [norm_sub_norm_le A B],by linarith,
      by linarith [mul_nonneg hm.le he.le]⟩
  have hd := (c.pow he.le k).gap.trans_lt (power_charge r p hi)
  exact (norm_le_norm_sub_add (A^k) (B^k)).trans
    ((add_le_add hd.le le_rfl).trans_eq (add_comm _ _))

theorem accumulate {a : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v) {i : ℕ} (hi : a i ≤ v/2)
    (h : ∀ j ≥ i, a (j+1) ≤ a j + (1/2:ℝ)^(j-i+2) * v) {j : ℕ} (hj : i ≤ j) : a j ≤ v := by
  suffices aux : a j + (1/2:ℝ)^(j-i+1) * v ≤ v from
    (le_add_of_nonneg_right (by positivity)).trans aux
  induction j, hj using Nat.le_induction with
  | base => rw [Nat.sub_self,zero_add,pow_one];linarith
  | succ j hj ih =>
    have h' := h j hj
    rw [show j+1-i+1=j-i+1+1 by omega,pow_succ]
    rw [show j-i+2=j-i+1+1 by omega,pow_succ (1/2:ℝ) (j-i+1)] at h'
    linarith

theorem common_sparse (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ j in atTop, ‖direct r p j ^ k‖ ≤ ε^k ∧
      ‖reverseOp r p j ^ k‖ ≤ ε^k ∧ ‖operator (r.a j).state.o ^ k‖ ≤ ε^k := by
  obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const he).exists
  let k := (p i).selection.k
  have hv : 0 ≤ rate i ^ k := pow_nonneg (rate_pos i).le k
  have le : rate i ^ k ≤ ε^k := pow_le_pow_left₀ (rate_pos i).le hi.le _
  refine ⟨k,(p i).selection.one,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  refine ⟨le_trans ?_ le,le_trans ?_ le,le_trans ?_ le⟩
  · exact accumulate (a := fun m => ‖direct r p m ^ k‖) hv (tight_powers r p i).2.2.1
      (fun m h => gap_powers r p h (tight_powers r p m).1 (tight_direct_step r p m)) hj
  · exact accumulate (a := fun m => ‖reverseOp r p m ^ k‖) hv (tight_powers r p i).2.2.2
      (fun m h => gap_powers r p h (tight_powers r p m).2.1 (tight_reverse_step r p m)) hj
  · exact accumulate (a := fun m => ‖operator (r.a m).state.o ^ k‖) hv
      (p i).selection.small_power (fun _ h => power_step r p h) hj

theorem quasi_endpoints :
    ∃ T R : Op OneSpace, Tendsto (direct r p) atTop (𝓝 T) ∧
      Tendsto (reverseOp r p) atTop (𝓝 R) ∧ spectralRadius ℂ T = 0 ∧ spectralRadius ℂ R = 0 := by
  obtain ⟨T,R,ht,hr,_⟩ := endpoint_limits r p
  refine ⟨T,R,ht,hr,small_powers _ ?_,small_powers _ ?_⟩
  · intro ε he
    obtain ⟨k,hk,h⟩ := common_sparse r p ε he
    exact ⟨k,hk,le_of_tendsto ((ht.pow k).norm) (h.mono fun _ e => e.1)⟩
  · intro ε he
    obtain ⟨k,hk,h⟩ := common_sparse r p ε he
    exact ⟨k,hk,le_of_tendsto ((hr.pow k).norm) (h.mono fun _ e => e.2.1)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
