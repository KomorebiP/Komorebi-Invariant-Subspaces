module
public import CopiedFunction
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

def onCut (m : ℕ) (ψ : Functional) : Space :=
  embed (fun i => if i < m then ψ (atom i) else 0) ‖ψ‖ fun i => by
    split
    · exact (ψ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _))
    · rw [norm_zero];exact norm_nonneg _

theorem onCut_at (m : ℕ) (ψ : Functional) (i : ℕ) :
    onCut m ψ i = if i < m then ψ (atom i) else 0 := rfl

theorem onCut_inside (m : ℕ) (ψ : Functional) : Inside m (onCut m ψ) :=
  fun _ h => ite_eq_right (not_lt_of_ge h)

theorem projected_atom (c : Cut) (hρ : 0 < ρ) (i : ℕ) :
    Cut.project (c.basis hρ) c.m (atom i) = if i < c.m then atom i else 0 := by
  ext j
  rw [Cut.basis,c.reassemble hρ (c.factor_pos hρ) le_rfl]
  by_cases he : j = i
  · subst j
    split <;> rfl
  · have h : atom i j = 0 := ite_eq_right he
    split_ifs <;> simp [h]

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def densityVec (n : ℕ) := (2^n:ℂ) • onCut (widthAt r p n) (r.a n).state.o.ψ

def density (n : ℕ) := stepFunction r p n (densityVec r p n)

def oldDensity (n : ℕ) : Space :=
  embed _ (‖densityVec r p n‖) (show ∀ i, ‖dup r p n (densityVec r p n) i‖ ≤ ‖densityVec r p n‖ by
    intro i
    let x := densityVec r p n
    have h := (p n).height
    change ‖(slot 0 x + slot (p n).link.H x) (i/(p n).link.d) (i%(p n).link.d)‖ ≤ ‖x‖
    rw [Pi.add_apply,slot,slot]
    split_ifs <;> first | omega | simp [BoundedContinuousFunction.norm_coe_le_norm])

theorem density_copy (n : ℕ) :
    stepFunction r p (n+1) (oldDensity r p n) = density r p n := by
  apply same_function
  · intro j hj
    rw [densityVec,BoundedContinuousFunction.smul_apply,onCut_inside _ _ j hj,smul_zero]
  · rfl

theorem density_row (n i : ℕ) : densityVec r p n i = 2^n * (p n).row (atom i) := by
  rw [densityVec,BoundedContinuousFunction.smul_apply,onCut_at,Visit.row,
    (p n).link.step.data.prev,projected_atom,apply_ite (r.a n).state.o.ψ,map_zero]
  rfl

theorem old_value (n i : ℕ) :
    oldDensity r p n i = 2^(n+1) *
      coeffs (p n).link.d (doubleRow (p n).link.H (p n).row) i := by
  let j := i/(p n).link.d
  let k := i%(p n).link.d
  let x := densityVec r p n
  change (slot 0 x + slot (p n).link.H x) j k = 2^(n+1) *
    (doubleRow (p n).link.H (p n).row j) (atom k)
  rw [Pi.add_apply,BoundedContinuousFunction.add_apply,slot,slot,doubleRow,add_apply]
  unfold x
  split_ifs <;> simp only [density_row,smul_apply,smul_eq_mul,zero_apply,
    show (0 : Space) k = 0 from rfl,pow_succ] <;> ring

def difference (n : ℕ) := densityVec r p (n+1) - oldDensity r p n

theorem total_error (n : ℕ) :
    size₁ (widthAt r p (n+1)) (difference r p n) ≤
      2^(n+1) * θ (r.a n).state n := by
  let m := widthAt r p (n+1)
  let e := (p n).link.bounds.2.2
  have le := (e.1.sum_le_tsum (Finset.range m) (fun _ _ => norm_nonneg _)).trans
    (e.2.trans (p n).selection.poly.2.1).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [difference,BoundedContinuousFunction.sub_apply,densityVec,
    BoundedContinuousFunction.smul_apply,onCut_at,ite_eq_left (Finset.mem_range.mp hi),
    old_value,smul_eq_mul,← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat]
  exact le_rfl

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
