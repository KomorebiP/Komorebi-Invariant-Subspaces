module
public import PolynomialBudget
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


namespace Budget

def rate (n : ℕ) := (1/2:ℝ)^n
def cost (n : ℕ) (ik : ℕ × ℕ) :=
  (1/2:ℝ)^(n-ik.1+2) * rate ik.1 ^ ik.2

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate;positivity
theorem cost_pos (n : ℕ) (ik : ℕ × ℕ) : 0 < cost n ik := by unfold cost rate;positivity

/-- One choice of k works simultaneously for the two orientations
of every admissible old compression and all zero paddings. -/
def Uniform (o : Old Ω) (n k : ℕ) (M : ℝ) :=
  ∀ (c : Cut), c.P = o.P → c.U = o.U → c.massAt = mass o.l o.p 0 →
  ∀ {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ}, c.m ≤ d →
    let a := (c.basis hρ).step c.m
    ‖a‖ ≤ M ∧ ‖flip d a‖ ≤ M ∧
    ‖a^k‖ ≤ rate n ^ k / 2 ∧ ‖flip d a ^ k‖ ≤ rate n ^ k / 2

theorem uniform (o : Old Ω) (n : ℕ) :
    ∃ M : ℝ, ∃ k : ℕ, 0 < M ∧ 0 < k ∧ Uniform o n k M := by
  obtain ⟨M,hM,h⟩ := old_bound o (one_pos : (0:ℝ) < 1)
  have hr := rate_pos n
  obtain ⟨D,hD,p⟩ := old_bound o (show 0 < rate n * (1/2) by positivity)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul D
  rw [mul_zero] at lim
  obtain ⟨k,hk,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨M,k,hM,hk,?_⟩
  intro c hp hu hm ρ hρ d hd
  have bd := h c hp hu hm hρ hd 1
  have pow := p c hp hu hm hρ hd k
  have le : D*(rate n*(1/2))^k ≤ rate n ^ k / 2 := by
    rw [mul_pow]
    calc
      _ = rate n ^ k * (D*(1/2)^k) := by ring
      _ ≤ rate n ^ k * (1/2) := mul_le_mul_of_nonneg_left small.le (by positivity)
      _ = _ := by ring
  exact ⟨by simpa using bd.1,by simpa using bd.2,pow.1.trans le,pow.2.trans le⟩

structure State (Ω : ℂ → ℂ) where
  o : Old Ω
  margin : ℝ
  pos : 0 < margin
  cap : margin ≤ 1
  threshold : ℕ
  large : 3 ≤ threshold
  family : Finset ℂ[X]
  dvd : ∀ q ∈ family, X^2 ∣ q
  powers : Finset (ℕ × ℕ)

def θ (s : State Ω) (n : ℕ) := charge n s.margin

structure Selection (s : State Ω) (n : ℕ) where
  M : ℝ
  k : ℕ
  pos : 0 < M
  one : 0 < k
  common : Uniform s.o n k M
  ξ : ℝ
  poly : Adequate s.family M (θ s n) ξ
  powers : ∀ ik ∈ insert (n,k) s.powers, (2*(M+1))^ik.2 * ξ < cost n ik

theorem select (s : State Ω) (n : ℕ) : Nonempty (Selection s n) := by
  obtain ⟨M,k,hM,hk,h⟩ := uniform s.o n
  obtain ⟨a,ha,ht,ha₁,hf,hs⟩ := allowance s.family M (positive_charge n s.pos)
  obtain ⟨b,hb,le⟩ := finite_floor (insert (n,k) s.powers)
    (fun ik => cost n ik / ((2*(M+1))^ik.2+1)) (fun i => by have := cost_pos n i;positivity)
  let ξ := min a b
  have hp : 0 < ξ := lt_min ha hb
  have l : ξ ≤ a := min_le_left _ _
  refine ⟨⟨M,k,hM,hk,h,ξ,⟨hp,l.trans_lt ht,l.trans ha₁,?_,?_⟩,?_⟩⟩
  · intro p hq
    have hn : 0 ≤ Splitting.size p (M+1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact (mul_le_mul_of_nonneg_left l hn).trans_lt (hf p hq)
  · exact fun p hq q hr => l.trans (hs p hq q hr)
  · intro i hi
    have e : ξ ≤ cost n i / ((2*(M+1))^i.2+1) := (min_le_right _ _).trans (le i hi)
    have e' := (le_div_iff₀ (by positivity)).mp e
    linarith

end Budget

end Block
end Krylov
end TQ.Bands
end
