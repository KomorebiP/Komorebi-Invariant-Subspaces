module
public import PhysicalTests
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


theorem copied (F : Frame) (hd : 0 < d) :
    repeated (synth F d) (chunk d (spike 0)) = slot 0 (F.x 0) := by
  have e : chunk d (spike 0) = slot 0 (atom 0) := by
    change chunk d (atom 0) = _
    simpa only [Nat.zero_div,Nat.zero_mod] using chunk_atom hd 0
  rw [e]
  funext j
  change synth F d (slot 0 (atom 0) j) = _
  rw [slot,slot]
  split
  · rw [synth_eval]
    simp [show ∀ i, atom 0 i = spike 0 i from fun _ => rfl,spike,ite_smul,hd]
  · exact map_zero _

theorem Link.copied {s : Choice} {o y : Old Ω} (p : Link s o y) :
    y.P.linear (spike 0) =
      flat p.d (slot 0 (columnVec o.P 0) + slot p.H (columnVec o.P 0)) := by
  let F := p.c.basis p.hρ
  have e : F.x 0 = columnVec o.P 0 := by
    change p.c.primal p.ρ (p.c.factor p.ρ) 0 = _
    rw [Cut.primal,Cut.scale,ite_eq_left p.c.pos,ite_eq_left p.c.pos,p.oldP,p.masses]
    simp [mass,product]
  have hd := p.c.pos.trans p.step.data.larger
  have yP : y.P = frontRows p.step p.hC := congrArg Old.P p.same
  rw [yP,front_linear]
  change flat p.d (make p.step (chunk p.d (spike 0))) = _
  rw [make_eq,Block.copied _ hd,e]
  exact congrArg (flat p.d) (copies p.σ (F.step p.d) _)

theorem Link.retained {s : Choice} {o y : Old Ω} (p : Link s o y) {i : ℕ}
    (hi : i ≤ s.retain) :
    y.ψ ((mass y.l y.p 0 i:ℂ) • columnVec y.P i) =
      o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i) := by
  rw [y.coeff,o.coeff,congrArg Old.u p.same]
  exact p.step.data.keep _ (by have := p.saved;omega)

/-- Every scheduled transition admits the two distinguished blocks,
a copied vector, all retained moments, and the finite family of tests.
The plan can prescribe its thresholds separately at each stage. -/
theorem Link.separate {s : Choice} {o y : Old Ω} (p : Link s o y)
    {b : ℝ} (hM : 0 < M) (hb : 0 < b) (he : s.tail ≤ b/(2*M)) :
    3 ≤ p.H+1 ∧ p.c.m < p.d ∧ y.p = p.d ∧
      y.P.linear (spike 0) =
        flat p.d (slot 0 (columnVec o.P 0) + slot p.H (columnVec o.P 0)) ∧
      (∀ i ≤ s.retain, y.ψ ((mass y.l y.p 0 i:ℂ) • columnVec y.P i) =
        o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i)) ∧
      (∀ n ≥ p.H, ∃ K : Cut, K.m = p.d*(n+1) ∧ K.massAt = mass y.l y.p 0 ∧
        K.P = y.P ∧ K.U = y.U) ∧ Tests (model y.P y.U y.l y.p) p.d p.H b M := by
  have hp : y.p = p.d := congrArg Old.p p.same
  refine ⟨by have := p.diag.length;omega,p.step.data.larger,hp,p.copied,fun _ h => p.retained h,
    ?_,p.tests hM hb he⟩
  intro n hn
  have hP : y.P = frontRows p.step p.hC := congrArg Old.P p.same
  have hU : y.U = backRows p.step p.hC := congrArg Old.U p.same
  rw [hp,hP,hU]
  exact admissible_cut p.step p.hC y.l y.pos n hn

end Block
end Krylov
end TQ.Bands
end
