import KomorebiLp.SlotOperators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Evaluate operator-valued matrix entries on a finite sum of slots. -/

namespace KomorebiLp.MatrixAction

open SlotOperators
open scoped ENNReal BigOperators

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def applyMatrix (A : Matrix ι ι (E →L[𝕜] E)) :
    Slots p ι E →L[𝕜] Slots p ι E :=
  (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (PiLp.proj p (fun _ : ι => E) j))

omit [DecidableEq ι] [Fact (1 ≤ p)] in
theorem applyMatrix_row (A : Matrix ι ι (E →L[𝕜] E)) (x : Slots p ι E) (i : ι) :
    applyMatrix A x i = ∑ j, A i j (x j) := by
  change (∑ j, (A i j).comp (PiLp.proj p (fun _ : ι => E) j)) x = _
  simp

/-- Matrix multiplication corresponds to composition of the slot actions. -/
noncomputable def ringHom : Matrix ι ι (E →L[𝕜] E) →+* (Slots p ι E →L[𝕜] Slots p ι E) where
  toFun := applyMatrix
  map_one' := by
    ext x i
    rw [applyMatrix_row, Finset.sum_eq_single i]
    · simp [one_apply_eq_self]
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  map_zero' := by
    ext x i
    simp [applyMatrix_row]
  map_add' A B := by
    ext x i
    simp [applyMatrix_row, Finset.sum_add_distrib]
  map_mul' A B := by
    ext x i
    simp only [applyMatrix_row, mul_apply_eq_comp, Matrix.mul_apply, sum_apply, map_sum]
    exact Finset.sum_comm

@[simp] theorem ringHom_apply (A : Matrix ι ι (E →L[𝕜] E)) (x : Slots p ι E) (i : ι) :
    ringHom A x i = ∑ j, A i j (x j) := applyMatrix_row A x i

end KomorebiLp.MatrixAction
