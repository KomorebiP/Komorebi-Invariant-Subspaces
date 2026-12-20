module
public import CoreMoves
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


def corePair (x : Core) : Core →ₗ[ℂ] ℂ := (form x).toLinearMap.comp vec

include p in
theorem move_core (a b h : Core) (ha : form h (vec a) ≠ 0) (hb : form h (vec b) ≠ 0) :
    ∃ U V : (Op OneSpace)ˣ, CoreUnits U V ∧ (U : Op OneSpace) (vec a) = vec b ∧
      ∀ z : Core, form a (vec z) = form b (vec z) → (V : Op OneSpace) (vec z) = vec z := by
  let s := (form h (vec a))⁻¹
  let t := -(form h (vec b))⁻¹
  have e : t+s+s*t*form h (vec (b-a)) = 0 := by
    rw [show vec (b-a) = vec b - vec a from rfl,map_sub]
    unfold s t
    field_simp
    ring
  obtain ⟨U,hu,hu'⟩ := shear_unit (b-a) h s t e
  obtain ⟨V,hv,hv'⟩ := shear_unit h (b-a) s t (by rw [core_symm r p];exact e)
  refine ⟨U,V,?_,?_,?_⟩
  · constructor <;> simp only [hu,hv,hu',hv'] <;> exact shear_compatible r p _ _ _
  · rw [hu,shear_apply,show vec (b-a) = vec b - vec a from rfl,show s * form h (vec a) = 1 from inv_mul_cancel₀ ha,one_smul]
    abel
  · intro z hz
    rw [hv,shear_apply,show form (b-a) (vec z) = form b (vec z) - form a (vec z) from rfl,hz,sub_self,mul_zero,zero_smul,add_zero]

include p in
theorem align_core (x y a b : Core) (hx : vec x ≠ 0) (hy : vec y ≠ 0)
    (ha : form a ≠ 0) (hb : form b ≠ 0) (pair : form a (vec x) = form b (vec y)) :
    ∃ U V : (Op OneSpace)ˣ, CoreUnits U V ∧ (U : Op OneSpace) (vec x) = vec y ∧
      (∀ z, form b ((U : Op OneSpace) z) = form a z) := by
  obtain ⟨h,h₁,h₂⟩ := avoid_two (V := Core) (corePair x) (corePair y)
    (core_test r p (core_faithful r p hx)) (core_test r p (core_faithful r p hy))
  obtain ⟨U,V,had,hu,_⟩ := move_core r p x y h (by rw [core_symm r p];exact h₁)
    (by rw [core_symm r p];exact h₂)
  let c : Core := ⟨((V : Op OneSpace) (vec b),(form b).comp (U : Op OneSpace)),
    had.right _ _ (common_core b)⟩
  have hc : form c ≠ 0 := by
    intro e
    apply hb
    ext z
    have he := DFunLike.congr_fun e ((↑U⁻¹ : Op OneSpace) z)
    change form b ((U : Op OneSpace) ((↑U⁻¹ : Op OneSpace) z)) = 0 at he
    rwa [Pairing.undo] at he
  obtain ⟨v,h₃,h₄⟩ := avoid_two (V := Core) (corePair c) (corePair a) (core_test r p hc) (core_test r p ha)
  obtain ⟨P,Q,had',hp,hq⟩ := move_core r p c a v (by rw [core_symm r p];exact h₃)
    (by rw [core_symm r p];exact h₄)
  have fix : (Q : Op OneSpace) (vec x) = vec x := hq x (by
    change form b ((U : Op OneSpace) (vec x)) = form a (vec x)
    rw [hu,pair])
  have eq : (form c).comp (Q : Op OneSpace) = form a := by
    apply row_ext r p
    intro f
    have e := had'.left _ _ (common_core c)
    rw [hp] at e
    exact (((graph_iff r p _ _).mp e) f).trans ((core_linear r p a f).symm)
  exact ⟨U*Q,P*V,had.mul had'.flip,by
    change (U : Op OneSpace) ((Q : Op OneSpace) (vec x)) = _
    rw [fix,hu],fun z => DFunLike.congr_fun eq z⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
