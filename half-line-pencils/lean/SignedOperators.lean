module
public import RepeatedOperators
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

theorem project_mul (d i j : ℕ) :
    project d i * project d j = if i = j then project d j else 0 := by
  ext x k
  rw [mul_apply_eq_comp,project_at,project_at]
  split_ifs <;> simp_all [project_at]

theorem projected_chunk (x : Space) (j : ℕ) (d k : ℕ) :
    chunk d (project d j x) k = if k = j then chunk d x k else 0 := by
  ext i
  rw [chunk_at]
  by_cases hi : i < d
  · rw [ite_eq_left hi,project_at,position k hi]
    split
    · rw [chunk_at,ite_eq_left hi]
    · rfl
  · rw [ite_eq_right hi]
    split
    · rw [chunk_at,ite_eq_right hi]
    · rfl

theorem repeat_commute (a : Op Space) (d j : ℕ) : Commute (repeatOp d a) (project d j) := by
  change repeatOp d a * project d j = project d j * repeatOp d a
  ext x i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,project_at,repeat_at,repeat_at,projected_chunk]
  split
  · rfl
  · rw [map_zero];rfl

def signedOp (d H : ℕ) (a : Op Space) :=
  (project d H - project d 0) * repeatOp d a

theorem signed_at (hH : 0 < H) (a : Op Space) (x : Space) (i : ℕ) :
    signedOp d H a x i = signAt H (i/d) • repeatOp d a x i := by
  rw [signedOp,mul_apply_eq_comp,sub_apply,BoundedContinuousFunction.sub_apply,
    project_at,project_at,signAt]
  split_ifs <;> simp_all

theorem signed_acts (hH : 0 < H) (a : Op Space) :
    Acts (signedOp d H a) (asSeq d (alternating H a)) := by
  intro x
  funext i
  rw [signed_at hH]
  rfl

theorem signed_norm (hH : 0 < H) (a : Op Space) (d : ℕ) :
    ‖signedOp d H a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  have le : ‖repeatOp d a x i‖ ≤ ‖a‖ * ‖x‖ :=
    ((repeatOp d a x).norm_coe_le_norm i).trans (((repeatOp d a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (repeat_norm _ _) (norm_nonneg _)))
  rw [signed_at hH,signAt]
  split_ifs <;> simp [le]
  positivity

variable {s y : State Ω} {n : ℕ} (v : Visit n s y)
namespace Visit
def a := (v.link.c.basis v.link.hρ).step v.link.c.m
def old := repeatOp v.link.d v.a
def scale := (amp v.link.η v.link.ρ v.link.d : ℂ)⁻¹

theorem height : 0 < v.link.H := by have := v.link.diag.length;omega

theorem first : ‖operator y.o - v.old‖ < v.selection.ξ :=
  ((represents y.o).sub (repeat_acts v.a v.link.d)).strict v.link.bounds.1

theorem second :
    ‖v.scale • operator y.o ^ v.link.d - signedOp v.link.d v.link.H v.a‖ < v.selection.ξ :=
  ((((represents y.o).pow v.link.d).scale v.scale).sub
    (signed_acts v.height v.a)).strict v.link.bounds.2.1

theorem bound : ‖v.a‖ ≤ v.selection.M :=
  (v.selection.common v.link.c v.link.oldP v.link.oldU v.link.masses
    v.link.hρ v.link.step.data.larger.le).1

theorem compare (k : ℕ) : ‖v.old^k‖ ≤ ‖operator s.o ^ k‖ :=
  repeat_cut v.link.oldP v.link.oldU v.link.masses v.link.hρ v.link.step.data.larger.le k

end Visit
end Budget

end Block
end Krylov
end TQ.Bands
end
