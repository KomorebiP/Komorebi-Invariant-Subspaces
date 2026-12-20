module
public import SimultaneousPencil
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



variable {s : Set ℝ}

def indicatorOne (hs : MeasurableSet s) (x : OneSpace) : OneSpace :=
  ((L1.integrable_coeFn x).indicator hs).toL1 _

theorem indicator_ae (hs : MeasurableSet s) (x : OneSpace) :
    indicatorOne hs x =ᵐ[half] s.indicator (⇑x) :=
  ((L1.integrable_coeFn x).indicator hs).coeFn_toL1

theorem norm_one_half (x : OneSpace) : ‖x‖ = ∫ t, ‖x t‖ ∂half := by
  simpa only [Integrable.toL1_coeFn] using lnorm (L1.integrable_coeFn x)

theorem indicator_split (hs : MeasurableSet s) (x : OneSpace) :
    ‖indicatorOne hs x‖ + ‖x-indicatorOne hs x‖ = ‖x‖ := by
  rw [norm_one_half,norm_one_half,norm_one_half,
    ← integral_add (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm]
  apply integral_congr_ae
  filter_upwards [indicator_ae hs x,Lp.coeFn_sub x (indicatorOne hs x)] with t e h
  rw [h,Pi.sub_apply,e]
  by_cases ht : t ∈ s <;> simp [ht]

def restrictOp (hs : MeasurableSet s) : Op OneSpace :=
  let L : OneSpace →ₗ[ℂ] OneSpace := {
    toFun := indicatorOne hs
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [indicator_ae hs (x+y),Lp.coeFn_add x y,
        Lp.coeFn_add (indicatorOne hs x) (indicatorOne hs y),
        indicator_ae hs x,indicator_ae hs y] with t h e k u v
      rw [h,k,Pi.add_apply,u,v]
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,Set.indicator_of_mem ht,e];rfl
      · simp [ht]
    map_smul' := by
      intro c x
      rw [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [indicator_ae hs (c • x),Lp.coeFn_smul c x,
        Lp.coeFn_smul c (indicatorOne hs x),indicator_ae hs x] with t h e k u
      rw [h,k,Pi.smul_apply,u]
      by_cases ht : t ∈ s <;> simp [ht,e] }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (indicator_split hs x)

theorem indicator_common (hs : MeasurableSet s) : Compatible (restrictOp hs) (restrictOp hs) := by
  intro x φ h g M hg hb y hy
  have b (t) : ‖s.indicator g t‖ ≤ M := by
    by_cases ht : t ∈ s
    · simpa [ht] using hb t
    simpa [ht] using (norm_nonneg _).trans (hb t)
  have f : indicatorOne hs y =ᵐ[half] s.indicator g := by
    filter_upwards [indicator_ae hs y,hy] with t e a
    rw [e]
    by_cases ht : t ∈ s <;> simp [ht,a]
  refine (h _ M (hg.indicator hs) b _ f).trans ?_
  change (∫ t, s.indicator g t * x t ∂half) = ∫ t, g t * indicatorOne hs x t ∂half
  apply integral_congr_ae
  filter_upwards [indicator_ae hs x] with t e
  rw [e]
  by_cases ht : t ∈ s <;> simp [ht]

def spatialMask (hs : MeasurableSet s) : Mask :=
  ⟨restrictOp hs,indicator_common hs,indicator_split hs⟩

theorem common_integral {f : ℝ → ℂ} (hf : Integrable f volume) (hb : ∀ t, ‖f t‖ ≤ M)
    (x : OneSpace) (hx : x =ᵐ[half] f) : Common x (functional hf hb) := by
  intro g N hg h y hy
  change (∫ t, f t * y t ∂half) = ∫ t, g t * x t ∂half
  exact integral_congr_ae (by filter_upwards [hx,hy] with t e k;rw [e,k,mul_comm])

def ofFunction {f : ℝ → ℂ} (hf : Integrable f volume) (hb : ∀ t, ‖f t‖ ≤ M) : Core :=
  let h : Integrable f half := hf.restrict
  ⟨(h.toL1 f,functional hf hb),common_integral hf hb _ h.coeFn_toL1⟩

theorem vec_function {f : ℝ → ℂ} (hf : Integrable f volume) (hb : ∀ t, ‖f t‖ ≤ M) :
    vec (ofFunction hf hb) =ᵐ[half] f := (show Integrable f half from hf.restrict).coeFn_toL1

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
