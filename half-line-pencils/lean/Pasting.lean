module
public import SpatialCuts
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

def tests (X : Exact E) (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (C : ℝ) : Set (F →ₗ[ℂ] E →ₗ[ℂ] ℂ) :=
  {g | ∃ S : Duo, S.Bound C ∧ ∀ y x, g y x = B (X.lift S x) y}

def testOf (X : Exact E) (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (S : Duo) :
    F →ₗ[ℂ] E →ₗ[ℂ] ℂ := (B.comp (X.lift S).toLinearMap).flip

theorem paste_cost (P Q : Mask) {S T : Duo} (hs : S.Bound C) (ht : T.Bound C)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : (paste P Q S T a b).Bound C := by
  have hc := (norm_nonneg _).trans hs.1
  have est {U V : Op OneSpace} (h : ‖U‖ ≤ C) (k : ‖V‖ ≤ C) (P Q : Mask) (x : OneSpace) :
      ‖a • Q.op (U (P.op x)) + b • (V (x-P.op x) - Q.op (V (x-P.op x)))‖ ≤ C * ‖x‖ := by
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul]
    have u := (U.le_opNorm (P.op x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have v := (V.le_opNorm (x-P.op x)).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))
    apply le_trans (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ((Q.part _).trans u))
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ((Q.other _).trans v)))
    rw [← mul_add,P.partition]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    simp only [paste,Duo.plus,Duo.times,Duo.scale,add_apply,smul_apply,mul_apply_eq_comp,Mask.restA]
    exact est hs.1 ht.1 P Q x
  · apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    simp only [paste,Duo.plus,Duo.times,Duo.scale,add_apply,smul_apply,mul_apply_eq_comp,Mask.restB]
    exact est hs.2 ht.2 Q P x

theorem paste_eval (P Q : Mask) (S T : Duo) (x : E) (y : F)
    (hv : ∀ z w, B (X.lift Q.pair z) w = B z (Y.lift Q.pair w)) (a b : ℂ) :
    B (X.lift (paste P Q S T a b) x) y =
      a * B (X.lift S (X.lift P.pair x)) (Y.lift Q.pair y) +
      b * B (X.lift T (x-X.lift P.pair x)) (y-Y.lift Q.pair y) := by
  simp only [paste,Mask.rest,X.lift_plus,X.lift_scale,X.lift_times,X.lift_diff,
    X.lift_unit,mul_apply_eq_comp,add_apply,smul_apply,sub_apply,show ∀ z : E, (1 : Op E) z = z from fun _ => rfl,
    map_add,map_smul,map_sub,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_eq_mul,hv]
  ring

theorem Spatial.truncations (h : Spatial X Y B) (x : E) (y : F) (C : ℝ) :
    ∃ u v : ℕ → Core, Pairing.Truncations (tests X B C) y x
      (fun i => Y.inc (v i)) (fun j => X.inc (u j)) := by
  obtain ⟨P,p',hp,lp⟩ := h.truncate x
  obtain ⟨Q,q',hq,lq⟩ := h.dual y
  choose u hu using p'
  choose v hv using q'
  refine ⟨u,v,⟨?_,?_,?_,?_⟩⟩
  · refine ⟨C*‖x‖*‖y‖,?_⟩
    rintro _ ⟨f,⟨S,hs,e⟩,rfl⟩
    change ‖f y x‖ ≤ _
    rw [e]
    exact (h.holder _ _).trans (mul_le_mul_of_nonneg_right
      (((X.lift S).le_opNorm x).trans (mul_le_mul_of_nonneg_right (X.bound S hs) (norm_nonneg _)))
      (norm_nonneg _))
  · rintro f ⟨S,_,e⟩
    simp only [e,← hv]
    exact lq _
  · rintro f ⟨S,_,e⟩ i
    simp only [e,← hu,h.right,X.read_lift,Duo.act_eval]
    simpa only [h.right,X.read_lift,Duo.act_eval] using lp (Y.inc (S.swap.coreMap (v i)))
  · rintro i j f ⟨S,hs,e⟩ g ⟨T,ht,k⟩ a b ha hb
    let W := paste (P j) (Q i) S T a b
    refine ⟨testOf X B W,⟨W,paste_cost _ _ hs ht ha hb,fun _ _ => rfl⟩,?_⟩
    rw [e,k,← hu,← hv]
    exact paste_eval _ _ _ _ x y (hq i) a b

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
