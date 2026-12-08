import KomorebiLp.Wiring
import KomorebiLp.MatrixAction

/-! Match a tridiagonal matrix of operators with its three slot maps. -/

namespace KomorebiLp.Banded

open SlotOperators
open scoped ENNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}

abbrev EntryMatrix := Matrix (Fin (N + 1)) (Fin (N + 1)) (E →L[𝕜] E)

def upper (A : EntryMatrix (𝕜 := 𝕜) (E := E) (N := N)) (i : Fin (N + 1)) : E →L[𝕜] E :=
  if i = Fin.last N then 0 else A i (finRotate (N + 1) i)

omit [Fact (1 ≤ p)] in
theorem entry_at_or_above (B U : Fin (N + 1) → E →L[𝕜] E) (τ : 𝕜)
    (hU : U (Fin.last N) = 0) (i j : Fin (N + 1)) (hij : i.val ≤ j.val) :
    Wiring.entry B U τ i j = (if j = i then B i else 0) + (if i.val + 1 = j.val then U i else 0) := by
  have hlower : (if j = (finRotate (N + 1)).symm i then Wiring.lowerEntry (E := E) τ i else 0) = 0 := by
    by_cases hi : i = 0
    · simp [Wiring.lowerEntry, hi]
    · have hn : j ≠ (finRotate (N + 1)).symm i := fun h => by
        have hv := congrArg Fin.val h
        rw [coe_finRotate_symm_of_ne_zero hi] at hv
        have hi' : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
        omega
      simp only [hn, ite_false]
  have hupper : (if j = finRotate (N + 1) i then U i else 0) = (if i.val + 1 = j.val then U i else 0) := by
    by_cases hi : i = Fin.last N
    · simp [hi, hU]
    · have hn : j = finRotate (N + 1) i ↔ i.val + 1 = j.val := by
        rw [← Fin.val_inj, coe_finRotate_of_ne_last hi, eq_comm]
      simp only [hn]
  simp only [Wiring.entry, hlower, add_zero, hupper]

omit [Fact (1 ≤ p)] in
theorem entry_eq (A : EntryMatrix (𝕜 := 𝕜) (E := E) (N := N)) (τ : 𝕜)
    (hlow : ∀ (i j : Fin (N + 1)), j.val < i.val → A i j = if j.val + 1 = i.val then τ • 1 else 0)
    (hhigh : ∀ (i j : Fin (N + 1)), i.val + 1 < j.val → A i j = 0) (i j : Fin (N + 1)) :
    Wiring.entry (fun k => A k k) (upper A) τ i j = A i j := by
  have hu : upper A (Fin.last N) = 0 := by simp [upper]
  by_cases hbelow : j.val < i.val
  · rw [Wiring.entry_below_diagonal _ _ _ hu i j hbelow, hlow i j hbelow]
  · rw [entry_at_or_above _ _ _ hu i j (by omega)]
    by_cases he : j = i
    · subst j
      simp
    · have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
      by_cases hnext : i.val + 1 = j.val
      · have hin : i ≠ Fin.last N := fun h => by
          have hj := j.isLt
          simp [h] at hnext
          omega
        have hs : finRotate (N + 1) i = j := Fin.ext ((coe_finRotate_of_ne_last hin).trans hnext)
        simp [he, hnext, upper, hin, hs]
      · simp only [he, hnext, ite_false, zero_add]
        exact (hhigh i j (by omega)).symm

theorem action_eq (A : EntryMatrix (𝕜 := 𝕜) (E := E) (N := N)) (τ : 𝕜)
    (hlow : ∀ (i j : Fin (N + 1)), j.val < i.val → A i j = if j.val + 1 = i.val then τ • 1 else 0)
    (hhigh : ∀ (i j : Fin (N + 1)), i.val + 1 < j.val → A i j = 0) :
    (MatrixAction.ringHom A : Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E) =
      Wiring.assembled (fun k => A k k) (upper A) τ := by
  ext x i
  simp only [MatrixAction.ringHom_apply, Wiring.assembled_apply_sum, entry_eq A τ hlow hhigh]

end KomorebiLp.Banded
