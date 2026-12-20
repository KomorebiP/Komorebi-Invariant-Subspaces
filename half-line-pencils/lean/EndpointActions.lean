module
public import SumWitness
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


structure Duo where
  A : Op OneSpace
  B : Op OneSpace
  left : Compatible A B
  right : Compatible B A

namespace Duo

def swap (S : Duo) : Duo := ⟨S.B,S.A,S.right,S.left⟩

def coreMap (S : Duo) : Core →ₗ[ℂ] Core where
  toFun x := ⟨(S.A (vec x),(form x).comp S.B),S.left _ _ (common_core x)⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add S.A (vec x) (vec y)
    · exact ContinuousLinearMap.ext (fun _ => rfl)
  map_smul' c x := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_smul S.A c (vec x)
    · exact ContinuousLinearMap.ext (fun _ => rfl)

def act (S : Duo) (x : Probe) : Probe := x.comp S.swap.coreMap

theorem act_eval (S : Duo) (x : Probe) (a : Core) : S.act x a = x (S.swap.coreMap a) := rfl

theorem act_one (S : Duo) (v : OneSpace) :
    S.act (fromOne v) = fromOne (S.A v) := rfl

theorem act_row (S : Duo) (φ : Row) :
    S.act (fromRow φ) = fromRow (φ.comp S.B) := rfl

theorem act_sum (S : Duo) (v : OneSpace) (φ : Row) :
    S.act (fromOne v + fromRow φ) = fromOne (S.A v) + fromRow (φ.comp S.B) := rfl

def unit : Duo := ⟨1,1,fun _ _ e => e,fun _ _ e => e⟩
def nil : Duo := ⟨0,0,by
  intro x φ _ g M hg hb y _
  change φ 0 = functional hg hb 0
  rw [map_zero,map_zero],by
  intro x φ _ g M hg hb y _
  change φ 0 = functional hg hb 0
  rw [map_zero,map_zero]⟩

def times (S T : Duo) : Duo := ⟨S.A*T.A,T.B*S.B,S.left.mul T.left,T.right.mul S.right⟩

theorem compat_add {A B C D : Op OneSpace} (h : Compatible A B) (k : Compatible C D) :
    Compatible (A+C) (B+D) := by
  intro x φ hx g M hg hb y hy
  rw [ContinuousLinearMap.comp_apply,add_apply,map_add,add_apply,map_add]
  exact congrArg₂ (· + ·) (h x φ hx g M hg hb y hy) (k x φ hx g M hg hb y hy)

theorem compat_smul {A B : Op OneSpace} (h : Compatible A B) (z : ℂ) : Compatible (z • A) (z • B) := by
  intro x φ hx g M hg hb y hy
  rw [ContinuousLinearMap.comp_apply,smul_apply,map_smul,smul_apply,map_smul]
  exact congrArg (z • ·) (h x φ hx g M hg hb y hy)

def plus (S T : Duo) : Duo :=
  ⟨S.A+T.A,S.B+T.B,compat_add S.left T.left,compat_add S.right T.right⟩

def scale (S : Duo) (z : ℂ) : Duo :=
  ⟨z • S.A,z • S.B,compat_smul S.left z,compat_smul S.right z⟩

def diff (S T : Duo) : Duo := S.plus (T.scale (-1))

theorem diff_A (S T : Duo) : (S.diff T).A = S.A - T.A := by
  change S.A + (-1:ℂ) • T.A = _
  rw [neg_one_smul,sub_eq_add_neg]

theorem diff_B (S T : Duo) : (S.diff T).B = S.B - T.B := diff_A S.swap T.swap

def Bound (S : Duo) (C : ℝ) := ‖S.A‖ ≤ C ∧ ‖S.B‖ ≤ C

theorem Bound.swap {S : Duo} (h : S.Bound C) : S.swap.Bound C := ⟨h.2,h.1⟩

theorem Bound.times {S T : Duo} (h : S.Bound C) (k : T.Bound D) :
    (S.times T).Bound (C*D) := by
  have c := (norm_nonneg _).trans h.1
  have d' := (norm_nonneg _).trans k.1
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul h.1 k.1 (norm_nonneg _) c),?_⟩
  rw [mul_comm]
  exact (norm_mul_le T.B S.B).trans (mul_le_mul k.2 h.2 (norm_nonneg _) d')

theorem Bound.plus {S T : Duo} (h : S.Bound C) (k : T.Bound D) :
    (S.plus T).Bound (C+D) :=
  ⟨(norm_add_le _ _).trans (add_le_add h.1 k.1),(norm_add_le _ _).trans (add_le_add h.2 k.2)⟩

theorem Bound.scale {S : Duo} (h : S.Bound C) (z : ℂ) :
    (S.scale z).Bound (‖z‖*C) :=
  ⟨(norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)),
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))⟩

end Duo
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
