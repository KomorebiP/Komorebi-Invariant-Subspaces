module
public import IntegralSeparation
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

theorem carry_stable {T : Op E} (h : StableTests X T) (U : (Op E)ˣ)
    {P : Duo} (hu : (U : Op E) = X.lift P) :
    StableTests X ((U : Op E) * T * ↑U⁻¹) := by
  intro x hx φ hf hs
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
  obtain ⟨f,hf'⟩ := h _ hz _ hp (by rw [hu];exact hs.comp P)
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


theorem simultaneous_stable {S : Duo} (hs : BuiltPair S.A S.B) :
    StableTests X (X.lift S) ∧
    StableTests X (X.lift S.swap) := by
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
  obtain ⟨t₁,t₂⟩ := stable_both (X := X) r p hz D ht hr
  have a := carry_stable t₁ W hw
  have b := carry_stable t₂ Z hw₁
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


theorem integral_orbits [Nontrivial F] {S : Duo} (hs : BuiltPair S.A S.B) (f : Functions X)
    (h : ∀ y : F, y ≠ 0 → ∃ φ : E →L[ℂ] ℂ, φ ≠ 0 ∧ (∀ x, B x y = φ x) ∧ ∃ g, Density f φ g) :
    Pairing.WeakTails B (X.lift S) ∧ Pairing.WeakTails B (X.lift S.swap) := by
  have test (T : Op E) (t : StableTests X T) : Pairing.Separates B T := by
    intro x hx y hy
    obtain ⟨φ,hφ,eq,g,d⟩ := h y hy
    obtain ⟨q,hq⟩ := t x hx φ hφ (d.stable (S := S) hs)
    exact ⟨q,by rw [eq];exact hq⟩
  obtain ⟨a,b⟩ := simultaneous_stable (X := X) (S := S) hs
  exact ⟨(test _ a).weak,(test _ b).weak⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
