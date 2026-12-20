module
public import GridPairing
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


theorem bounded_short (n : ℕ) (x : Probe) {v : Space} (hv : Inside (widthAt r p n) v)
    (_hm : 0 < M) (hz : ‖v‖ ≤ M) (hw : ‖grid r p n x‖ ≤ M) :
    M * shortfall r p n v 0 (grid r p n x) + ‖x (patch r p n v)‖ ≤
      M * massAtLevel r p n v := by
  apply le_trans (add_le_add le_rfl (grid_abs r p n x hv))
  rw [shortfall,massAtLevel,mul_left_comm M (rate n),mul_left_comm M (rate n),← mul_add,
    size₁,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _).le
  apply Finset.sum_le_sum
  intro i _
  rw [sub_zero]
  have hv' := (v.norm_coe_le_norm i).trans hz
  have hw' := ((grid r p n x).norm_coe_le_norm i).trans hw
  rcases le_total ‖v i‖ ‖grid r p n x i‖ with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith [mul_le_mul_of_nonneg_right hv' (norm_nonneg (grid r p n x i))]

theorem bounded_visible {x : Probe} (hx : ∃ n, ∃ i < widthAt r p n, 0 < ‖grid r p n x i‖)
    (hb : BddAbove (Set.range fun q : ℕ × ℕ => ‖grid r p q.1 x q.2‖)) :
    Witness r p (fun j => grid r p j x) := by
  let s := Set.range fun q : ℕ × ℕ => ‖grid r p q.1 x q.2‖
  let B := sSup s
  have ub (n i) : ‖grid r p n x i‖ ≤ B := le_csSup hb ⟨(n,i),rfl⟩
  obtain ⟨k,l,_,kl⟩ := hx
  have hp := kl.trans_le (ub k l)
  obtain ⟨_,⟨⟨n,i⟩,rfl⟩,he⟩ := exists_lt_of_lt_csSup (show s.Nonempty from Set.range_nonempty _)
    (show B*31/32 < sSup s by change B*31/32 < B;linarith)
  change B*31/32 < ‖grid r p n x i‖ at he
  have hi : i < widthAt r p n := by
    by_contra hn
    rw [grid_in r p n x i (le_of_not_gt hn),norm_zero] at he
    linarith
  let f := tiles r p n ((B:ℂ) • atom i)
  have eq : coreStep r p f = (B:ℂ) • patch r p n (atom i) :=
    map_smul (patch r p n) (B:ℂ) (atom i)
  have fm : ‖intoOne r p f‖ = B * rate n := by
    change ‖vec (coreStep r p f)‖ = _
    rw [eq,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,atom_mass r p n hi]
  have fb : ‖form (coreStep r p f)‖ ≤ B := by
    rw [eq,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le ((form_patch r p n _).trans (Cut.atom_bound _))
  refine short_witness r p _ f 0 le_rfl (mul_pos hp (rate_pos n)) ?_
  filter_upwards [ref_late r p f] with j hj
  have hj' := (ref_norm r p f hj.1).trans fm
  constructor
  · simp only [excess,sub_zero,max_eq_left (norm_nonneg _)]
    exact hj'.ge
  have e := bounded_short r p j x (ref_in r p f j) hp ((ref_bound r p f hj.1).trans fb)
    ((BoundedContinuousFunction.norm_le hp.le).mpr (ub j))
  rw [hj',ref_patch r p f hj.1,eq,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,grid_atom r p n x hi] at e
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_lt_mul_of_pos_left he (mul_pos hp (rate_pos n))]

theorem bounded_witness {x : Probe} (h : SumProbe x) (hx : x ≠ 0)
    (hb : BddAbove (Set.range fun q : ℕ × ℕ => ‖grid r p q.1 x q.2‖)) :
    Witness r p (fun j => grid r p j x) :=
  bounded_visible r p (grid_ne r p h hx) hb

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
