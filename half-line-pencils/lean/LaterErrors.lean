module
public import AdaptiveStage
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

theorem charge_tail {m : ℕ → ℝ} (hp : ∀ n, 0 < m n) (hm : Antitone m)
    (n : ℕ) {μ : ℝ} (h : m n ≤ μ) :
    Summable (fun k => charge (n+k) (m (n+k))) ∧
    (∑' k, charge (n+k) (m (n+k))) ≤ (1/4:ℝ)^n * μ / 128 := by
  let c := (1/4:ℝ)^n * (μ/256)
  have hμ := (hp n).trans_le h
  have hc : 0 ≤ c := by unfold c;positivity
  have hq : Summable (fun k : ℕ => (1/4:ℝ)^k * c) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right c
  have le (k) : charge (n+k) (m (n+k)) ≤ (1/4:ℝ)^k*c := by
    have e := (hm (Nat.le_add_right n k)).trans h
    unfold charge c
    rw [pow_add]
    calc
      _ ≤ (1/4:ℝ)^n*(1/4:ℝ)^k*(μ/256) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le
    (fun k => (positive_charge (n+k) (hp _)).le) le hq
  refine ⟨hs,(hs.tsum_le_tsum le hq).trans ?_⟩
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)]
  have eq : (1/4:ℝ)^n*μ/128 = 2*c := by unfold c;ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) hc

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

include p in
theorem decreasing : Antitone fun n => (r.a n).state.margin := by
  apply antitone_nat_of_succ_le
  intro n
  exact (p n).margin.trans_le (min_le_left _ _)

theorem later_error (n : ℕ) :
    Summable (fun k => θ (r.a (n+1+k)).state (n+1+k)) ∧
      (∑' k, θ (r.a (n+1+k)).state (n+1+k)) ≤ (1/4:ℝ)^(n+1) * (p n).μ / 128 :=
  charge_tail (fun i => (r.a i).state.pos) (decreasing r p) (n+1)
    ((p n).margin.trans_le (min_le_right _ _))

theorem cuts_grow (n : ℕ) :
    3*(p n).link.c.m ≤ (p (n+1)).link.c.m := by
  have ht := (p n).threshold
  have large : (r.a (n+1)).state.threshold ≤ (p (n+1)).link.c.m := (p (n+1)).link.large
  rw [ht] at large
  exact (Nat.mul_le_mul (by have := (p n).link.diag.length;omega)
    (p n).link.step.data.larger.le).trans large

theorem power_active {i n : ℕ} (h : i ≤ n) :
    (i,(p i).selection.k) ∈ insert (n,(p n).selection.k) (r.a n).state.powers := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.mem_insert_self _ _
  | succ n _ ih =>
    apply Finset.mem_insert_of_mem
    rw [(p n).powers]
    exact ih

theorem power_charge {i n : ℕ} (h : i ≤ n) :
    (2*((p n).selection.M+1))^(p i).selection.k * (p n).selection.ξ <
      (1/2:ℝ)^(n-i+2) * rate i ^ (p i).selection.k :=
  (p n).selection.powers _ (power_active r p h)

theorem family_grows (n : ℕ) :
    (r.a n).state.family ⊆ (r.a (n+1)).state.family ∧
    (p n).R ⊆ (r.a (n+1)).state.family ∧
    ∀ f ∈ (r.a n).state.family, ∀ g ∈ (r.a n).state.family,
      Splitting.test (root f) (root g) (p n).link.d
        (amp (p n).link.η (p n).link.ρ (p n).link.d : ℂ)⁻¹ ∈ (r.a (n+1)).state.family := by
  rw [(p n).family]
  exact extend_spec _ _ _ _

end Budget

end Block
end Krylov
end TQ.Bands
end
