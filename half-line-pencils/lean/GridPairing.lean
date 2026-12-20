module
public import Averaging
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
theorem same_probe (a : Core) : fromOne (vec a) = fromRow (form a) :=
  LinearMap.ext fun z => core_symm r p z a

theorem grid_core (n : ℕ) (a : Core) :
    grid r p n (fromOne (vec a)) = restricted r p n (form a) := by
  rw [same_probe r p,grid_row]

theorem ref_bound (z : spanSteps r p) {n : ℕ} (h : SimpleAt r p n z.val) :
    ‖refAt r p z n‖ ≤ ‖form (coreStep r p z)‖ := by
  rw [← grid_ref r p z h]
  exact le_trans (le_of_eq (congrArg norm (grid_core r p n (coreStep r p z))))
    (restricted_norm r p n _)

def SumProbe (x : Probe) : Prop := ∃ a φ, x = fromOne a + fromRow φ

theorem grid_limit {x : Probe} (h : SumProbe x) (a : Core) :
    Tendsto (fun n => x (patch r p n (grid r p n (fromOne (vec a)))))
      atTop (𝓝 (x a)) := by
  obtain ⟨v,φ,rfl⟩ := h
  have u : Tendsto (fun n => rowMean r p n (form a) v) atTop (𝓝 (form a v)) := rowMean_lim r p _ _
  have w : Tendsto (fun n => φ (avgOne r p n (vec a))) atTop (𝓝 (φ (vec a))) :=
    φ.continuous.continuousAt.tendsto.comp (avgOne_limit r p _)
  apply (u.add w).congr
  intro n
  rw [LinearMap.add_apply]
  apply congrArg₂ (· + ·)
  · rw [grid_core]
    rfl
  · rfl

theorem grid_ne {x : Probe} (h : SumProbe x) (hx : x ≠ 0) :
    ∃ n, ∃ i < widthAt r p n, 0 < ‖grid r p n x i‖ := by
  by_contra! hn
  apply hx
  apply LinearMap.ext
  intro a
  apply tendsto_nhds_unique (grid_limit r p h a)
  apply (tendsto_const_nhds (x := (0:ℂ))).congr
  intro n
  rw [← grid_eval r p n x (grid_in r p n _)]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [norm_le_zero_iff.mp (hn n i (Finset.mem_range.mp hi)),mul_zero]),mul_zero]

theorem grid_abs (n : ℕ) (x : Probe) {v : Space} (hv : Inside (widthAt r p n) v) :
    ‖x (patch r p n v)‖ ≤ rate n * ∑ i ∈ Finset.range (widthAt r p n),
      ‖v i‖ * ‖grid r p n x i‖ := by
  rw [← grid_eval r p n x hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos n)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (rate_pos _).le
  exact Finset.sum_le_sum fun _ _ => (norm_mul _ _).le

theorem grid_atom (n : ℕ) (x : Probe) {i : ℕ} (hi : i < widthAt r p n) :
    ‖x (patch r p n (atom i))‖ = rate n * ‖grid r p n x i‖ := by
  rw [grid_at,ite_eq_left hi,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rate_pos n),mul_inv_cancel_left₀ (rate_pos n).ne']

theorem atom_mass (n : ℕ) {i : ℕ} (hi : i < widthAt r p n) :
    ‖vec (patch r p n (atom i))‖ = rate n := by
  rw [vec_patch,realized_norm]
  simp [size₁,show ∀ j, atom i j = spike i j from fun _ => rfl,spike,apply_ite norm,hi]

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
