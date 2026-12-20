module
public import EndpointActions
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


/-- Comparison of the K-functionals for the couple (L¹,L∞), stated
directly on decompositions with an arbitrarily small slack. -/
def KBelow (z x : Probe) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ (a : OneSpace) (φ : Row), x = fromOne a + fromRow φ →
    ∀ ε : ℝ, 0 < ε → ∃ (b : OneSpace) (ψ : Row), z = fromOne b + fromRow ψ ∧
      ‖b‖ + t * ‖ψ‖ ≤ C * (‖a‖ + t * ‖φ‖) + ε

/-- A fully symmetric intermediate space in its K-monotone presentation.
The common vectors and their scalar evaluations use the fixed half-line couple. -/
structure Exact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  read : E →ₗ[ℂ] Probe
  inj : Function.Injective read
  sum : ∀ x, SumProbe (read x)
  inc : Core →ₗ[ℂ] E
  core_eq : ∀ a, read (inc a) = fromOne (vec a)
  mono : ∀ x z (C : ℝ), 0 ≤ C → KBelow z (read x) C →
    ∃ y, read y = z ∧ ‖y‖ ≤ C * ‖x‖

theorem Duo.below (S : Duo) (h : S.Bound C) (x : Probe) : KBelow (S.act x) x C := by
  intro t ht a φ e ε he
  rw [e,S.act_sum]
  refine ⟨S.A a,φ.comp S.B,rfl,le_trans ?_ (le_add_of_nonneg_right he.le)⟩
  have u := (S.A.le_opNorm a).trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _))
  have v := (φ.opNorm_comp_le S.B).trans (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))
  linarith [mul_le_mul_of_nonneg_left v ht.le]

namespace Exact
variable (X : Exact E)

theorem image (S : Duo) (x : E) : ∃ y, X.read y = S.act (X.read x) := by
  have h : S.Bound (max ‖S.A‖ ‖S.B‖) := ⟨le_max_left _ _,le_max_right _ _⟩
  obtain ⟨y,hy,_⟩ := X.mono x _ _ ((norm_nonneg _).trans h.1) (S.below h _)
  exact ⟨y,hy⟩

def value (S : Duo) (x : E) := (X.image S x).choose

theorem value_eq (S : Duo) (x : E) : X.read (X.value S x) = S.act (X.read x) := (X.image S x).choose_spec

def line (S : Duo) : E →ₗ[ℂ] E where
  toFun := X.value S
  map_add' x y := by
    apply X.inj
    rw [map_add,value_eq,value_eq,value_eq,map_add]
    rfl
  map_smul' c x := by
    apply X.inj
    rw [RingHom.id_apply,map_smul,value_eq,value_eq,map_smul]
    rfl

theorem line_bound (S : Duo) (h : S.Bound C) (x : E) : ‖X.line S x‖ ≤ C * ‖x‖ := by
  obtain ⟨y,hy,le⟩ := X.mono x _ C ((norm_nonneg _).trans h.1) (S.below h _)
  rwa [show X.line S x = y from X.inj ((X.image S x).choose_spec.trans hy.symm)]

def lift (S : Duo) : Op E := (X.line S).mkContinuous (max ‖S.A‖ ‖S.B‖)
  (X.line_bound S ⟨le_max_left _ _,le_max_right _ _⟩)

theorem bound (S : Duo) (h : S.Bound C) : ‖X.lift S‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h.1) (X.line_bound S h)

theorem read_lift (S : Duo) (x : E) : X.read (X.lift S x) = S.act (X.read x) :=
  (X.image S x).choose_spec

theorem lift_inc (S : Duo) (a : Core) : X.lift S (X.inc a) = X.inc (S.coreMap a) := by
  apply X.inj
  rw [read_lift,core_eq,core_eq]
  rfl

theorem lift_unit : X.lift Duo.unit = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply X.inj
  rw [read_lift]
  rfl

theorem lift_times (S T : Duo) : X.lift (S.times T) = X.lift S * X.lift T := by
  apply ContinuousLinearMap.ext
  intro x
  apply X.inj
  rw [mul_apply_eq_comp,read_lift,read_lift,read_lift]
  rfl

end Exact
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
