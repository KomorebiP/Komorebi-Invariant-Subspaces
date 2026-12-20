module
public import SpaceSeparation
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

theorem Duo.extAB {S T : Duo} (ha : S.A = T.A) (hb : S.B = T.B) : S = T := by
  cases S
  cases T
  simp only at ha hb
  subst_vars
  rfl

theorem paired_units {P Q : Duo} (hu : P.times Q = Duo.unit) (hv : Q.times P = Duo.unit)
    (X : Exact E) : ∃ W : (Op E)ˣ, (W : Op E) = X.lift P ∧ (↑W⁻¹ : Op E) = X.lift Q :=
  ⟨⟨X.lift P,X.lift Q,by rw [← X.lift_times,hu,X.lift_unit],by rw [← X.lift_times,hv,X.lift_unit]⟩,rfl,rfl⟩

theorem simultaneous_forward {S : Duo} (hs : BuiltPair S.A S.B) (h : Spatial X Y B) :
    Pairing.Separates B (X.lift S) := by
  obtain ⟨_,_,_,_,r,p,T,R,U,V,hz,ht,hr,hu,ea,eb⟩ := hs
  let D : Duo := ⟨T,R,(transpose_limits r p ht hr).1,(transpose_limits r p ht hr).2⟩
  let P : Duo := ⟨U,V,hu.left,hu.right⟩
  let Q : Duo := ⟨↑U⁻¹,↑V⁻¹,hu.leftInv,hu.rightInv⟩
  have e : P.times Q = Duo.unit := Duo.extAB (Units.mul_inv U) (Units.inv_mul V)
  have f : Q.times P = Duo.unit := Duo.extAB (Units.inv_mul U) (Units.mul_inv V)
  obtain ⟨W,hw,hw'⟩ := paired_units e f X
  obtain ⟨Z,hz',_⟩ := paired_units
    (show P.swap.times Q.swap = Duo.unit from Duo.extAB (Units.mul_inv V) (Units.inv_mul U))
    (show Q.swap.times P.swap = Duo.unit from Duo.extAB (Units.inv_mul V) (Units.mul_inv U)) Y
  have adj : Pairing.Adjoint B W Z := by
    rw [hw,hz']
    exact spatial_adjoint r p h P
  have test := (separates_space r p hz h D ht hr).transport adj
  have eq : S = (P.times D).times Q := by
    apply Duo.extAB ea
    change S.B = (↑V⁻¹ : Op OneSpace) * (R * ↑V)
    rw [eb,mul_assoc]
  rw [hw,hw'] at test
  rw [eq,X.lift_times,X.lift_times]
  exact test

theorem simultaneous_tests {S : Duo} (hs : BuiltPair S.A S.B) (h : Spatial X Y B) :
    Pairing.Adjoint B (X.lift S) (Y.lift S.swap) ∧
      Pairing.Separates B (X.lift S) ∧ Pairing.Separates B (X.lift S.swap) := by
  have test := simultaneous_forward (S := S) hs h
  have rev := simultaneous_forward (S := S) hs h.flip
  obtain ⟨_,_,_,_,r,p,_⟩ := hs
  exact ⟨spatial_adjoint r p h S,test,rev.transpose (spatial_adjoint r p h.flip S)⟩

theorem Exact.quasi [CompleteSpace E] (X : Exact E) (S : Duo)
    (ha : spectralRadius ℂ S.A = 0) (hb : spectralRadius ℂ S.B = 0) :
    spectralRadius ℂ (X.lift S) = 0 := by
  apply small_powers
  intro ε he
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((TQ.power_upper S.A (r := ε) (by simp [TQ.radius,ha,he])).and
     (TQ.power_upper S.B (r := ε) (by simp [TQ.radius,hb,he])))).exists
  refine ⟨n,hn,?_⟩
  rw [← Duo.lift_power]
  apply X.bound
  rw [Duo.Bound,Duo.power_A,Duo.power_B]
  exact ⟨h₁.le,h₂.le⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
