module
public import NormSeparation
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

theorem carry_norm {T : Op E} (h : Pairing.Separates (evaluation E) T) (U : (Op E)ˣ) :
    Pairing.Separates (evaluation E) ((U : Op E) * T * ↑U⁻¹) := by
  intro x hx φ hf
  let W := (U : Op E)*T*↑U⁻¹
  let z := (↑U⁻¹ : Op E) x
  have hz : z ≠ 0 := fun e => hx (by rw [← Pairing.undo U x];exact (congrArg (U : Op E) e).trans (map_zero _))
  have hp : φ.comp (U : Op E) ≠ 0 := by
    intro eq
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    have e := DFunLike.congr_fun eq ((↑U⁻¹ : Op E) y)
    rw [ContinuousLinearMap.comp_apply,Pairing.undo] at e
    exact e
  obtain ⟨f,hf'⟩ := h _ hz _ hp
  have eq : orbitMap W (W x) f = (U : Op E) (orbitMap T (T z) f) := by
    change (aeval W f) (W x) = (U : Op E) ((aeval T f) (T z))
    rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [smul_apply,smul_apply,map_smul,show W^n = _ from U.conj_pow T n]
    change _ • (U : Op E) ((T^n) ((↑U⁻¹ : Op E) ((U : Op E) (T z)))) = _
    rw [Pairing.back]
  refine ⟨f,?_⟩
  change 0 < (φ (orbitMap W (W x) f)).re
  rw [eq]
  exact hf'


theorem simultaneous_norm {S : Duo} (hs : BuiltPair S.A S.B) (h : OrderContinuous X) :
    Pairing.Separates (evaluation E) (X.lift S) ∧
    Pairing.Separates (evaluation E) (X.lift S.swap) := by
  obtain ⟨_,_,_,_,r,p,T,R,U,V,hz,ht,hr,hu,ea,eb⟩ := hs
  let D : Duo := ⟨T,R,(transpose_limits r p ht hr).1,(transpose_limits r p ht hr).2⟩
  let P : Duo := ⟨U,V,hu.left,hu.right⟩
  let Q : Duo := ⟨↑U⁻¹,↑V⁻¹,hu.leftInv,hu.rightInv⟩
  have e : P.times Q = Duo.unit := Duo.extAB (Units.mul_inv U) (Units.inv_mul V)
  have f : Q.times P = Duo.unit := Duo.extAB (Units.inv_mul U) (Units.mul_inv V)
  obtain ⟨W,hw,hw'⟩ := paired_units e f X
  obtain ⟨Z,hw₁,hw₂⟩ := paired_units
    (show Q.swap.times P.swap = Duo.unit from Duo.extAB (Units.inv_mul V) (Units.mul_inv U))
    (show P.swap.times Q.swap = Duo.unit from Duo.extAB (Units.mul_inv V) (Units.inv_mul U)) X
  obtain ⟨t₁,t₂⟩ := norm_both r p hz h D ht hr
  have a := carry_norm t₁ W
  have b := carry_norm t₂ Z
  have eq : S = (P.times D).times Q := by
    apply Duo.extAB ea
    change S.B = (↑V⁻¹ : Op OneSpace) * (R * ↑V)
    rw [eb,mul_assoc]
  have eq' : S.swap = (Q.swap.times D.swap).times P.swap := by
    apply Duo.extAB eb
    change S.A = (U : Op OneSpace) * (T * ↑U⁻¹)
    rw [ea,mul_assoc]
  rw [hw,hw'] at a
  rw [hw₁,hw₂] at b
  constructor
  · rw [eq,X.lift_times,X.lift_times]
    exact a
  · rw [eq',X.lift_times,X.lift_times]
    exact b

theorem norm_orbits [Nontrivial E] {S : Duo} (hs : BuiltPair S.A S.B) (h : OrderContinuous X) :
    (NoInvariant (X.lift S) ∧ Pairing.NormTails (X.lift S)) ∧
    (NoInvariant (X.lift S.swap) ∧ Pairing.NormTails (X.lift S.swap)) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  obtain ⟨ψ,hψ,_⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  let _ : Nontrivial (E →L[ℂ] ℂ) := ⟨ψ,0,fun e => by rw [e,norm_zero] at hψ;exact zero_ne_one hψ⟩
  obtain ⟨t,u⟩ := simultaneous_norm (S := S) hs h
  exact ⟨t.norm (fun φ => ⟨φ,fun _ => rfl⟩),u.norm (fun φ => ⟨φ,fun _ => rfl⟩)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
