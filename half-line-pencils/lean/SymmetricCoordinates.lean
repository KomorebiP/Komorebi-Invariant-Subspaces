module
public import SymmetricSpaces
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
open scoped ENNReal ComplexConjugate


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


theorem InSum.probe {f : ℝ → ℂ} (h : InSum f) : ∃ z, Reads z f := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨_,fun v => (sum_reads a b v).trans ?_⟩
  exact integral_congr_ae (by filter_upwards [e] with u hu;rw [hu])

namespace FullySymmetric

variable (X : FullySymmetric E)

def read : E →ₗ[ℂ] Probe where
  toFun := fun x => (X.sum x).probe.choose
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    rw [LinearMap.add_apply,(X.sum (x+y)).probe.choose_spec v,
      (X.sum x).probe.choose_spec v,(X.sum y).probe.choose_spec v,
      ← integral_add ((X.sum x).product v) ((X.sum y).product v)]
    apply integral_congr_ae
    filter_upwards [X.add x y] with t h
    rw [h,mul_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro v
    rw [RingHom.id_apply,LinearMap.smul_apply,smul_eq_mul,(X.sum (c • x)).probe.choose_spec v,
      (X.sum x).probe.choose_spec v,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [X.smul c x] with t h
    rw [h,mul_left_comm]

theorem reads (x) : Reads (X.read x) (X.val x) := (X.sum x).probe.choose_spec

theorem read_inj : Function.Injective X.read := by
  intro x y e
  apply X.inj
  apply integral_unique (X.sum x).local_int (X.sum y).local_int
  intro v
  rw [← X.reads x v,← X.reads y v,e]

theorem core_exists (a : Core) : ∃ x, X.val x =ᵐ[half] ⇑(vec a) :=
  X.contains _ (memLp_top_of_bound (Lp.aestronglyMeasurable _) _ (core_ae a))

theorem core_read (a : Core) :
    X.read (X.core_exists a).choose = fromOne (vec a) := by
  apply LinearMap.ext
  intro v
  change X.read _ _ = form v (vec a)
  rw [X.reads _ v,form_eval]
  exact integral_congr_ae (by filter_upwards [(X.core_exists a).choose_spec] with t ht;rw [ht])

def inclusion : Core →ₗ[ℂ] E where
  toFun := fun a => (X.core_exists a).choose
  map_add' := by
    intro a b
    apply X.read_inj
    rw [map_add X.read,X.core_read,X.core_read,X.core_read,map_add]
    exact LinearMap.ext fun v => map_add (form v) (vec a) (vec b)
  map_smul' := by
    intro c a
    apply X.read_inj
    rw [RingHom.id_apply,map_smul X.read,X.core_read,X.core_read,map_smul]
    exact LinearMap.ext fun v => map_smul (form v) c (vec a)

end FullySymmetric
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
