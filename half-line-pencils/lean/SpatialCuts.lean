module
public import LiftAlgebra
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


/-- A spatial restriction and its complement split the L¹ norm exactly. -/
structure Mask where
  op : Op OneSpace
  common : Compatible op op
  partition : ∀ x, ‖op x‖ + ‖x - op x‖ = ‖x‖

def Mask.pair (P : Mask) : Duo := ⟨P.op,P.op,P.common,P.common⟩

def Mask.rest (P : Mask) : Duo := Duo.unit.diff P.pair

theorem Mask.part (P : Mask) (x : OneSpace) : ‖P.op x‖ ≤ ‖x‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (P.partition x)

theorem Mask.other (P : Mask) (x : OneSpace) : ‖x - P.op x‖ ≤ ‖x‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (P.partition x)

theorem Mask.restA (P : Mask) (x : OneSpace) : P.rest.A x = x - P.op x := by
  rw [rest,Duo.diff_A,sub_apply]
  rfl

theorem Mask.restB (P : Mask) (x : OneSpace) : P.rest.B x = x - P.op x := P.restA x

def paste (P Q : Mask) (S T : Duo) (a b : ℂ) : Duo :=
  (((Q.pair.times S).times P.pair).scale a).plus (((Q.rest.times T).times P.rest).scale b)

theorem paste_estimate (P Q : Mask) {S T : Op OneSpace} (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x : OneSpace) :
    ‖a • Q.op (S (P.op x)) + b • (T (x-P.op x) - Q.op (T (x-P.op x)))‖ ≤ ‖x‖ := by
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul]
  have u := (S.le_opNorm (P.op x)).trans (mul_le_of_le_one_left (norm_nonneg _) hs)
  have v := (T.le_opNorm (x-P.op x)).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans ((Q.part _).trans u))
    ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ((Q.other _).trans v))).trans_eq (P.partition x)

theorem paste_bound (P Q : Mask) {S T : Duo} (hs : S.Bound 1) (ht : T.Bound 1)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (paste P Q S T a b).Bound 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [paste,Duo.plus,Duo.times,Duo.scale,add_apply,smul_apply,
      mul_apply_eq_comp,Mask.restA,one_mul]
    exact paste_estimate P Q hs.1 ht.1 ha hb x
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [paste,Duo.plus,Duo.times,Duo.scale,add_apply,smul_apply,
      mul_apply_eq_comp,Mask.restB,one_mul]
    exact paste_estimate Q P hs.2 ht.2 ha hb x

/-- Köthe duality in a spatial presentation. The only adjointness imposed
here is the integral identity for multiplication by indicators. -/
structure Spatial (X : Exact E) (Y : Exact F) (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) : Prop where
  holder : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖
  left : ∀ a y, B (X.inc a) y = Y.read y a
  right : ∀ x a, B x (Y.inc a) = X.read x a
  truncate : ∀ x : E, ∃ U : ℕ → Mask,
    (∀ i, ∃ a, X.lift (U i).pair x = X.inc a) ∧
    (∀ i z w, B (X.lift (U i).pair z) w = B z (Y.lift (U i).pair w)) ∧
    ∀ y, Tendsto (fun i => B (X.lift (U i).pair x) y) atTop (𝓝 (B x y))
  dual : ∀ y : F, ∃ V : ℕ → Mask,
    (∀ j, ∃ a, Y.lift (V j).pair y = Y.inc a) ∧
    (∀ j z w, B (X.lift (V j).pair z) w = B z (Y.lift (V j).pair w)) ∧
    ∀ x, Tendsto (fun j => B x (Y.lift (V j).pair y)) atTop (𝓝 (B x y))

variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}
theorem Spatial.flip (h : Spatial X Y B) : Spatial Y X B.flip := by
  refine ⟨fun y x => (h.holder x y).trans_eq (mul_comm _ _),fun a y => h.right y a,
    fun x a => h.left a x,?_,?_⟩
  · intro y
    obtain ⟨V,e,v,t⟩ := h.dual y
    exact ⟨V,e,fun i z w => (v i w z).symm,t⟩
  · intro x
    obtain ⟨U,e,u,t⟩ := h.truncate x
    exact ⟨U,e,fun i z w => (u i w z).symm,t⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
