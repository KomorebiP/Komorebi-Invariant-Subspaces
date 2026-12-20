module
public import EndpointGraph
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


theorem core_linear (x : Core) : Represents r p (vec x) (form x) :=
  (graph_iff r p _ _).mp (common_core x)

include p in
theorem core_test {φ : Row} (h : φ ≠ 0) : ∃ x : Core, φ (vec x) ≠ 0 := by
  by_contra! hn
  exact h (row_ext r p fun f => hn (coreStep r p f))

include p in
theorem core_faithful {x : Core} (h : vec x ≠ 0) : form x ≠ 0 := by
  intro e
  obtain ⟨ψ,_,eq⟩ := exists_dual_vector ℂ (vec x) (norm_ne_zero_iff.mpr h)
  have hn := rep_limit r p (core_linear r p x) ψ
  have he : ψ (vec x) = 0 := by
    apply tendsto_nhds_unique hn
    simp [e,restricted]
  rw [eq] at he
  exact (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) he

include p in
theorem vec_faithful {x : Core} (h : form x ≠ 0) : vec x ≠ 0 := by
  obtain ⟨y,hy⟩ := core_test r p h
  intro e
  rw [core_symm r p x y,e,map_zero] at hy
  exact hy rfl

def shear (v h : Core) (s : ℂ) : Op OneSpace := 1 + s • (form h).smulRight (vec v)

theorem shear_apply (v h : Core) (s : ℂ) (x : OneSpace) :
    shear v h s x = x + (s * form h x) • vec v := by
  rw [← smul_smul]
  rfl

include p in
theorem shear_compatible (v h : Core) (s : ℂ) : Compatible (shear v h s) (shear h v s) := by
  intro x φ hx
  let z : Core := ⟨(x,φ),hx⟩
  have eq : φ (vec h) = form h x := core_symm r p z h
  have e : φ.comp (shear h v s) = φ + (s * form h x) • form v := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,shear_apply,map_add,map_smul,eq]
    change φ y + (s * form v y) * form h x = φ y + (s * form h x) * form v y
    ring
  rw [shear_apply,e]
  exact common_core (z + (s * form h x) • v)

theorem shear_cancel (v h : Core) (s t : ℂ)
    (he : t + s * (1+t * form h (vec v)) = 0) :
    shear v h s * shear v h t = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp,shear_apply,shear_apply,map_add,map_smul,add_assoc,← add_smul]
  have e : t * form h x + s * (form h x + (t * form h x) • form h (vec v)) = 0 := by
    rw [smul_eq_mul]
    linear_combination (form h x) * he
  rw [e,zero_smul,add_zero]
  rfl

theorem shear_unit (v h : Core) (s t : ℂ) (he : t+s+s*t*form h (vec v) = 0) :
    ∃ U : (Op OneSpace)ˣ, (U : Op OneSpace) = shear v h s ∧
      (↑U⁻¹ : Op OneSpace) = shear v h t :=
  ⟨⟨_,_,shear_cancel v h s t (by linear_combination he),
    shear_cancel v h t s (by linear_combination he)⟩,rfl,rfl⟩

structure CoreUnits (U V : (Op OneSpace)ˣ) : Prop where
  left : Compatible U V
  right : Compatible V U
  leftInv : Compatible ↑U⁻¹ ↑V⁻¹
  rightInv : Compatible ↑V⁻¹ ↑U⁻¹

theorem CoreUnits.flip {U V : (Op OneSpace)ˣ} (h : CoreUnits U V) : CoreUnits V U :=
  ⟨h.right,h.left,h.rightInv,h.leftInv⟩

theorem CoreUnits.mul {U V P Q : (Op OneSpace)ˣ} (h : CoreUnits U V) (k : CoreUnits P Q) :
    CoreUnits (U*P) (Q*V) :=
  ⟨h.left.mul k.left,k.right.mul h.right,k.leftInv.mul h.leftInv,h.rightInv.mul k.rightInv⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
