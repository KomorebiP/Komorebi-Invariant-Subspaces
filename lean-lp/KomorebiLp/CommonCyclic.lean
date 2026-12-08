import KomorebiLp.CommonSlots

/-! Cyclicity is witnessed by invertibility of a real matrix of orbit columns. -/

namespace KomorebiLp.CommonCyclic

open CommonMatrix Module
open scoped ENNReal Matrix

set_option maxHeartbeats 500000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}

def columns (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (A ^ j.val *ᵥ w) i

noncomputable def seed (p : ℝ≥0∞) (w : Fin d → ℝ) : Space 𝕜 p (Fin d) :=
  WithLp.toLp p (fun i => (w i : 𝕜))

theorem columns_action (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (i : Fin d) :
    realAction (𝕜 := 𝕜) (p := p) (columns A w) (PiLp.single p i 1) =
      (realAction A ^ i.val) (seed p w) := by
  ext j
  rw [← map_pow, realAction_apply]
  change action (p := p) ((columns A w).map (algebraMap ℝ 𝕜)) (PiLp.single p i 1) j = _
  rw [action_single]
  change ((∑ k, (A ^ i.val) j k * w k : ℝ) : 𝕜) = ∑ k, ((A ^ i.val) j k : 𝕜) * (w k : 𝕜)
  push_cast
  rfl

noncomputable def basis (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (h : IsUnit (columns A w)) : Basis (Fin d) 𝕜 (Space 𝕜 p (Fin d)) :=
  let e := ContinuousLinearEquiv.ofUnit (h.map (realAction (𝕜 := 𝕜) (p := p))).unit
  (PiLp.basisFun p 𝕜 (Fin d)).map e.toLinearEquiv

theorem basis_cyclic (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (h : IsUnit (columns A w)) (i : Fin d) :
    basis (𝕜 := 𝕜) (p := p) A w h i = (realAction A ^ i.val) (seed p w) := by
  let e := ContinuousLinearEquiv.ofUnit (h.map (realAction (𝕜 := 𝕜) (p := p))).unit
  change e ((PiLp.basisFun p 𝕜 (Fin d)) i) = _
  rw [PiLp.basisFun_apply]
  change ((h.map (realAction (𝕜 := 𝕜) (p := p))).unit.val) (PiLp.single p i 1) = _
  rw [IsUnit.unit_spec, columns_action]

theorem columns_isUnit (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (b : Basis (Fin d) ℝ (Space ℝ p (Fin d)))
    (h : ∀ i, b i = (realAction A ^ i.val) (seed p w)) : IsUnit (columns A w) := by
  let e := ((PiLp.basisFun p ℝ (Fin d)).equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = realAction (p := p) (columns A w) := by
    have h₁ : e.toContinuousLinearMap.toLinearMap =
        (realAction (p := p) (columns A w)).toLinearMap := by
      apply (PiLp.basisFun p ℝ (Fin d)).ext
      intro i
      change e ((PiLp.basisFun p ℝ (Fin d)) i) = realAction (p := p) (columns A w) ((PiLp.basisFun p ℝ (Fin d)) i)
      calc
        _ = b i := by
          change ((PiLp.basisFun p ℝ (Fin d)).equiv b (Equiv.refl _)) ((PiLp.basisFun p ℝ (Fin d)) i) = _
          simp only [Basis.equiv_apply, Equiv.refl_apply]
        _ = _ := by rw [PiLp.basisFun_apply, columns_action, h]
    exact DFunLike.ext _ _ (fun x => LinearMap.congr_fun h₁ x)
  have hu : IsUnit e.toContinuousLinearMap := e.toUnit.isUnit
  rw [he] at hu
  rw [realAction_eq_action] at hu
  have he' := hu.map (action (p := p)).symm.toRingHom
  change IsUnit ((action (p := p)).symm (action (p := p) (columns A w))) at he'
  simpa only [RingEquiv.symm_apply_apply] using he'

end KomorebiLp.CommonCyclic
