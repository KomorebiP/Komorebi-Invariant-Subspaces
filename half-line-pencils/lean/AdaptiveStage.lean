module
public import PowerBudget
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
variable {s y : State Ω} {n : ℕ}

def Selection.plan (a : Selection s n) : Choice where
  ξ := a.ξ
  positive := a.poly.1
  tail := lowerLevel n / (2 * upperLevel n)
  pos := div_pos (positive_lower n) (mul_pos (by norm_num) (positive_upper n))
  minCut := s.threshold
  retain := n
  ceiling _ := 1
  cap _ := one_pos

structure Visit (n : ℕ) (s y : State Ω) where
  selection : Selection s n
  link : Link selection.plan s.o y.o
  R : Finset ℂ[X]
  μ : ℝ
  positive : 0 < μ
  good : ∀ q ∈ R, X^link.d ∣ q ∧
    Contractive (aeval (model y.o.P y.o.U y.o.l y.o.p) q) ∧
    Endpoints (aeval (model y.o.P y.o.U y.o.l y.o.p) q)
  separate : ∀ z ∈ admissible (Finset.range link.d) (finalBlock link.H link.d)
      (lowerLevel n) (upperLevel n), ∃ q ∈ R,
    Summable (fun j => aeval (model y.o.P y.o.U y.o.l y.o.p) q z.1 j * z.2 j) ∧
    μ ≤ (bilinear (aeval (model y.o.P y.o.U y.o.l y.o.p) q z.1) z.2).re
  margin : y.margin = min s.margin μ
  threshold : y.threshold = (link.H+1)*link.d
  family : y.family = extend s.family R link.d (amp link.η link.ρ link.d : ℂ)⁻¹
  powers : y.powers = insert (n,selection.k) s.powers

theorem record (a : Selection s n) {o : Old Ω} (p : Link a.plan s.o o) :
    ∃ y : State Ω, y.o = o ∧ Nonempty (Visit n s y) := by
  obtain ⟨R,μ,hμ,hR,sep⟩ := p.tests (positive_upper n) (positive_lower n) le_rfl
  have hm : s.threshold ≤ p.c.m := p.large
  have hd : 3 < p.d := (s.large.trans hm).trans_lt p.step.data.larger
  have e : 3 ≤ (p.H+1)*p.d :=
    hd.le.trans (Nat.le_mul_of_pos_left p.d (Nat.succ_pos _))
  let z := (amp p.η p.ρ p.d : ℂ)⁻¹
  let y : State Ω := ⟨o,min s.margin μ,lt_min s.pos hμ,(min_le_left _ _).trans s.cap,
    (p.H+1)*p.d,e,extend s.family R p.d z,
    extend_dvd (by omega : 2 ≤ p.d) z s.dvd (fun q hq => (hR q hq).1),
    insert (n,a.k) s.powers⟩
  exact ⟨y,rfl,⟨⟨a,p,R,μ,hμ,hR,sep,rfl,rfl,rfl,rfl⟩⟩⟩

/-- The current state fixes the scalar error tolerance before
choosing the new cut, and records the margin only after the step. -/
def stages (hΩ : Differentiable ℂ Ω) : Schedule.Extension (State Ω) where
  p s := s.o.u
  live _ _ := True
  link n s y := Nonempty (Visit n s y)
  extend := by
    intro n s _ R hR
    obtain ⟨a⟩ := select s n
    let e := physicalStages hΩ (fun _ _ => a.plan)
    obtain ⟨η,ρ,B,J,hη,hρ,hr,hz,hB,hJ,go⟩ :=
      e.extend n s.o trivial (2*R) (by positivity)
    refine ⟨η,ρ,B,J,hη,hρ,by linarith,hz,hB,hJ,?_⟩
    filter_upwards [go] with d hd
    obtain ⟨o,_,⟨p⟩,eq⟩ := hd
    obtain ⟨y,rfl',hy⟩ := record a p
    exact ⟨y,trivial,hy,by rw [rfl'];exact eq⟩

def seedState (o : Old Ω) : State Ω :=
  ⟨o,1,one_pos,le_rfl,3,le_rfl,{0},by simp,∅⟩

end Budget

end Block
end Krylov
end TQ.Bands
end
