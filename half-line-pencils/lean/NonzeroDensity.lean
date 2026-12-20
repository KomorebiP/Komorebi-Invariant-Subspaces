module
public import DensitySeed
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


include p in
theorem model_bound (n : ℕ) :
    ‖operator (r.a n).state.o‖ + 2*(1/2:ℝ)^n ≤ ‖operator (r.a 0).state.o‖ + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [(p n).growth,theta_le (r.a n).state n]

def orbitCap (k : ℕ) :=
  (‖operator (r.a 0).state.o‖ + 2)^k * ‖startVec (r.a 0).state.o‖

theorem orbit_bound (n k : ℕ) (h : k < widthAt r p n) (t : ℝ) :
    ‖stepFunction r p n (((p n).a ^ k) (startVec (r.a n).state.o)) t‖ ≤ orbitCap r k := by
  have he : ‖operator (r.a n).state.o‖ ≤ ‖operator (r.a 0).state.o‖ + 2 :=
    (le_add_of_nonneg_right (by positivity)).trans (model_bound r p n)
  rw [(p n).retained_power h]
  let A := operator (r.a n).state.o
  let x := startVec (r.a n).state.o
  have hh (j : ℕ) : ‖(A ^ j) x‖ ≤ orbitCap r j := by
    induction j with
    | zero => simpa [orbitCap,x] using start_uniform r p n
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp]
      refine (A.le_opNorm _).trans ((mul_le_mul he ih (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [orbitCap,orbitCap,pow_succ',mul_assoc]
  exact (step_bound r p n _ _).trans (hh k)

theorem lower_mass {k n : ℕ} (h : k < widthAt r p n) (hm : momentAt (r.a n).state.o k = 1) :
    1 ≤ (∫ t, ‖density r p n t‖) * orbitCap r k := by
  let x := ((p n).a ^ k) (startVec (r.a n).state.o)
  have eq := (orbit_integral r p h).trans hm
  rw [← integral_mul_const]
  have ht := norm_integral_le_integral_norm (μ := volume)
    (fun t => density r p n t * stepFunction r p n x t)
  change (∫ t, density r p n t * stepFunction r p n x t) = 1 at eq
  rw [eq,norm_one] at ht
  refine ht.trans (integral_mono (product_integrable r p n _ x).norm
    ((density_integrable r p n).norm.mul_const _) ?_)
  intro t
  change ‖density r p n t * stepFunction r p n x t‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (orbit_bound r p n k h t) (norm_nonneg _)

theorem nonzero {k : ℕ} (hm : ∀ n, momentAt (r.a n).state.o k = 1)
    {g : ℝ → ℂ} (hg : Integrable g volume)
    (hd : ∀ n, (∫ t, ‖g t - density r p n t‖) ≤ 2*(1/2:ℝ)^n) :
    1 ≤ (∫ t, ‖g t‖) * orbitCap r k := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  have left := (lim.const_add (∫ t, ‖g t‖)).mul_const (orbitCap r k)
  rw [mul_zero,add_zero] at left
  refine ge_of_tendsto left ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  refine (lower_mass r p (hn.trans_lt (cut_large r p n)) (hm n)).trans
    (mul_le_mul_of_nonneg_right ?_ (by unfold orbitCap;positivity))
  have hi := density_integrable r p n
  have he := integral_mono hi.norm (hg.norm.add (hg.sub hi).norm)
    (fun t => by
      simp only [Pi.add_apply,Pi.sub_apply]
      linarith [norm_sub_norm_le (density r p n t) (g t),norm_sub_rev (g t) (density r p n t)])
  simp only [Pi.add_apply] at he
  rw [integral_add hg.norm (hg.sub hi).norm] at he
  exact he.trans (add_le_add le_rfl (hd n))

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
