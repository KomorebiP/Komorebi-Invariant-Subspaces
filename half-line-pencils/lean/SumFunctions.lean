module
public import LebesgueGraph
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


def InSum (f : ℝ → ℂ) : Prop :=
  ∃ (a : OneSpace) (b : InfinitySpace), f =ᵐ[half] fun t => a t + b t

def Reads (z : Probe) (f : ℝ → ℂ) : Prop :=
  ∀ a, z a = ∫ t, vec a t * f t ∂half

variable {f g : ℝ → ℂ} {z : Probe}

theorem InSum.aesm (h : InSum f) : AEStronglyMeasurable f half := by
  obtain ⟨a,b,e⟩ := h
  exact ((Lp.aestronglyMeasurable a).add (Lp.aestronglyMeasurable b)).congr e.symm

theorem InSum.local_int (h : InSum f) (s : Set ℝ) (hs : MeasurableSet s) (ht : half s < ∞) :
    IntegrableOn f s half := by
  obtain ⟨a,b,e⟩ := h
  exact ((L1.integrable_coeFn a).integrableOn.add (infinity_local b s hs ht)).congr
    (ae_restrict_of_ae e.symm)

theorem InSum.product (h : InSum f) (v : Core) : Integrable (fun t => vec v t * f t) half := by
  obtain ⟨a,b,e⟩ := h
  apply (((L1.integrable_coeFn a).bdd_mul (Lp.aestronglyMeasurable (vec v)) (core_ae v)).add
    (infinity_integrable b (vec v))).congr
  filter_upwards [e] with t ht
  rw [Pi.add_apply,ht,mul_add,mul_comm (vec v t) (b t)]

theorem sum_reads (a : OneSpace) (b : InfinitySpace) :
    Reads (fromOne a + fromRow (infinityDual b)) (fun t => a t + b t) := by
  intro v
  change form v a + infinityDual b (vec v) = _
  rw [form_eval,infinityDual_eval,← integral_add
    ((L1.integrable_coeFn a).bdd_mul (Lp.aestronglyMeasurable (vec v)) (core_ae v))
    (infinity_integrable b (vec v))]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_add,mul_comm (vec v t) (b t)]

theorem Reads.decompose (h : Reads z f) (hf : InSum f) (a : OneSpace) (b : InfinitySpace) :
    z = fromOne a + fromRow (infinityDual b) ↔ f =ᵐ[half] fun t => a t + b t := by
  have k : InSum (fun t => a t + b t) := ⟨a,b,EventuallyEq.rfl⟩
  constructor
  · intro e
    apply integral_unique hf.local_int k.local_int
    intro v
    rw [← h,← sum_reads a b v,e]
  intro e
  apply LinearMap.ext
  intro v
  rw [h,sum_reads a b v]
  exact integral_congr_ae (by filter_upwards [e] with t ht; rw [ht])

theorem Reads.sum (h : Reads z f) (hf : InSum f) : SumProbe z := by
  obtain ⟨a,b,e⟩ := hf
  exact ⟨_,_,(h.decompose ⟨a,b,e⟩ a b).mpr e⟩

theorem SumProbe.function {z : Probe} (h : SumProbe z) :
    ∃ f, Measurable f ∧ InSum f ∧ Reads z f := by
  obtain ⟨a,φ,rfl⟩ := h
  let b := infinityDual.symm φ
  refine ⟨fun t => a t + b t,(Lp.stronglyMeasurable a).measurable.add
    (Lp.stronglyMeasurable b).measurable,⟨a,b,EventuallyEq.rfl⟩,?_⟩
  simpa only [b,infinityDual.apply_symm_apply] using sum_reads a b

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
