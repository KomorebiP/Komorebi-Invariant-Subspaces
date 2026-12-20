module
public import DualVisibility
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


def RegularProbe (x : Probe) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧
    ∀ a : Core, ‖form a‖ ≤ 1 → ‖x a‖ ≤ ε + M * ‖vec a‖

theorem regular_witness {x : Probe} (h : RegularProbe x)
    (hx : ∃ n, ∃ i < widthAt r p n, 0 < ‖grid r p n x i‖) :
    Witness r p (fun j => grid r p j x) := by
  by_cases hb : BddAbove (Set.range fun q : ℕ × ℕ => ‖grid r p q.1 x q.2‖)
  · exact bounded_visible r p hx hb
  obtain ⟨M,hm,c⟩ := h 1 zero_lt_one
  have mp : 0 < M := by linarith
  let u := fun j => excess r p j (grid r p j x) M
  have test (j : ℕ) : ∃ a : spanSteps r p, ‖form (coreStep r p a)‖ ≤ 1 ∧
      u j = (x (coreStep r p a)).re - M * ‖intoOne r p a‖ := by
    obtain ⟨z,hz,hb',e⟩ := excess_test r p j (grid r p j x) mp
    rw [grid_pay r p j _ hz,massAtLevel,← realized_norm] at e
    exact ⟨tiles r p j z,(form_patch r p j z).trans hb',e⟩
  have bdd : BddAbove (Set.range u) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨a,ha,e⟩ := test j
    have he := (Complex.re_le_norm _).trans (c _ ha)
    change (x (coreStep r p a)).re ≤ 1 + M*‖intoOne r p a‖ at he
    change u j ≤ (1:ℝ)
    linarith
  let K := sSup (Set.range u)
  have ub (n : ℕ) : u n ≤ K := le_csSup bdd ⟨n,rfl⟩
  have kp : 0 < K := by
    obtain ⟨n,i,hi⟩ : ∃ n i, M < ‖grid r p n x i‖ := by
      by_contra! hn
      exact hb ⟨M,by rintro _ ⟨⟨n,i⟩,rfl⟩;exact hn n i⟩
    have hi' : i < widthAt r p n := by
      by_contra hn
      rw [grid_in r p n _ i (le_of_not_gt hn),norm_zero] at hi
      linarith
    apply lt_of_lt_of_le _ (ub n)
    apply mul_pos (rate_pos _)
    exact (lt_max_of_lt_left (sub_pos.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => le_max_right (‖grid r p n x j‖ - M) 0) (Finset.mem_range.mpr hi'))
  obtain ⟨D,hD,k⟩ := h (K/4) (by positivity)
  have dp : 0 < D := by linarith
  obtain ⟨_,⟨j,rfl⟩,lj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty u)
    (show K - K/(128*D) < sSup (Set.range u) from sub_lt_self _ (by positivity))
  obtain ⟨a,ha,e⟩ := test j
  have le := (Complex.re_le_norm _).trans (k _ ha)
  change (x (coreStep r p a)).re ≤ K/4 + D * ‖intoOne r p a‖ at le
  have g : K/(128*D) ≤ K/4 := by gcongr;linarith
  have low : K/2 ≤ D * ‖intoOne r p a‖ := by linarith [mul_nonneg mp.le (norm_nonneg (intoOne r p a))]
  have pos : 0 < ‖intoOne r p a‖ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) low) dp.le
  have small : K/(128*D) ≤ ‖intoOne r p a‖/32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply excess_witness r p x a ha pos hm
  intro n
  change u n ≤ _
  linarith [ub n]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
