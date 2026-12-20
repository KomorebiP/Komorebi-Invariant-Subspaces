module
public import SlotMatching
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


theorem primal_power_gap (n : ℕ) :
    ‖(p n).scale • (p (n+1)).a ^ (p n).link.d -
      signProjection r p n * advance r p n (p n).a‖ ≤ (p n).selection.ξ := by
  have hd := (p n).link.c.pos.trans (p n).link.step.data.larger
  apply le_trans _ ((norm_mul_le (chop (widthAt r p (n+1))) _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (chop_norm _)).trans (p n).second.le))
  apply le_of_eq
  congr 1
  ext x i
  have hp := cut_pow (p (n+1)).link.oldP (p (n+1)).link.oldU (p (n+1)).link.masses
    (p (n+1)).link.hρ hd x i
  simp only [signProjection,signedOp,advance,mul_apply_eq_comp,sub_apply,smul_apply,
    BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,project_at,chop_at]
  rw [show ((p (n+1)).a ^ (p n).link.d) x i = if i < widthAt r p (n+1) then
      (operator (r.a (n+1)).state.o ^ (p n).link.d) x i else 0 from hp]
  split_ifs <;> simp


local instance : NormOneClass (Op Space) where
  norm_one := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [one_mul];exact le_rfl)
    · have h := ((1 : Op Space).le_opNorm (atom 0)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _))
      have e := (atom 0).norm_coe_le_norm 0
      change ‖spike 0 0‖ ≤ ‖atom 0‖ at e
      simp only [spike,ite_true,norm_one] at e
      exact e.trans h


theorem primal_split (n : ℕ) {f g : ℂ[X]} (hf : f ∈ (r.a n).state.family)
    (hg : g ∈ (r.a n).state.family) :
    let v := p n
    let B := advance r p n ((p n).a)
    ‖aeval ((p (n+1)).a) (Splitting.test (root f) (root g) v.link.d v.scale) -
      (project v.link.d 0 * aeval B f + project v.link.d v.link.H * aeval B g)‖ < θ (r.a n).state n := by
  intro v B
  have ha : ‖B‖ ≤ v.selection.M :=
    (advance_norm r p n _).trans (v.selection.common v.link.c v.link.oldP v.link.oldU
      v.link.masses v.link.hρ le_rfl).1
  have hb : ‖signProjection r p n * B‖ ≤ v.selection.M :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (sign_bound r p n)).trans ha)
  have h := Splitting.split (root f) (root g) (positive_charge n (r.a n).state.pos)
    ((p (n+1)).a) B (project v.link.d 0) (project v.link.d v.link.H)
    (advance_commute r p n _ _) (advance_commute r p n _ _)
    (by rw [project_mul,ite_eq_left rfl]) (by rw [project_mul,ite_eq_left rfl])
    (by rw [project_mul,ite_eq_right v.height.ne]) (by rw [project_mul,ite_eq_right v.height.ne'])
    v.link.d v.scale ha hb v.selection.poly.1
    v.selection.poly.2.2.1 (v.selection.poly.2.2.2.2 f hf g hg)
    (tight_adjacent r p n) (primal_power_gap r p n)
  rw [times_root ((r.a n).state.dvd f hf),times_root ((r.a n).state.dvd g hg)] at h
  exact h

def frontOp (n j : ℕ) (q : ℂ[X]) :=
  project (p n).link.d j * aeval (advance r p n ((p n).a)) q

theorem front_norm (n : ℕ) {f g : ℂ[X]} (hf : X^2 ∣ f) (hg : X^2 ∣ g)
    (le : ‖aeval ((p n).a) f‖ ≤ C) (le' : ‖aeval ((p n).a) g‖ ≤ C) :
    ‖frontOp r p n 0 f + frontOp r p n (p n).link.H g‖ ≤ C := by
  have hc := (norm_nonneg _).trans le
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  have h {q : ℂ[X]} (hq : X^2 ∣ q) (he : ‖aeval ((p n).a) q‖ ≤ C) (i : ℕ) :
      ‖aeval (advance r p n ((p n).a)) q w i‖ ≤ C*‖w‖ := by
    rw [advance_poly r p n (acts_inside r p n) hq]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (((advance r p n _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((advance_norm r p n _).trans he) (norm_nonneg _)))
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  have hh := (p n).height
  simp only [frontOp,add_apply,BoundedContinuousFunction.add_apply,mul_apply_eq_comp,project_at]
  split_ifs <;> first | omega | simpa using h hf le i | simpa using h hg le' i | simp;positivity

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
