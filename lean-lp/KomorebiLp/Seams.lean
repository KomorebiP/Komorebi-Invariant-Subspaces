import Mathlib.Algebra.Module.LinearMap.End

/-! Algebraic power identity for the concatenation of equal-length chains. -/

namespace KomorebiLp.Seams

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

theorem advance_inside (S : Module.End R E) (g : ℕ → ℕ → E) (d : ℕ)
    (step : ∀ i j, i + 1 < d → S (g i j) = g (i + 1) j) :
    ∀ i j k, i + k < d → (S ^ k) (g i j) = g (i + k) j := by
  intro i j k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    exact step (i + k) j (by omega)

/-- There is one seam in every advance of length d. The terminal slot can be
represented by extending the array with zero vectors. -/
theorem advance_crossing (S : Module.End R E) (g : ℕ → ℕ → E) (d : ℕ) (ε : R)
    (step : ∀ i j, i + 1 < d → S (g i j) = g (i + 1) j)
    (seam : ∀ j, S (g (d - 1) j) = ε • g 0 (j + 1)) :
    ∀ i j, i < d → (S ^ d) (g i j) = ε • g i (j + 1) := by
  intro i j hi
  let k := d - 1 - i
  have hd : d = i + (k + 1) := by dsimp [k]; omega
  have hk : i + k = d - 1 := by dsimp [k]; omega
  calc
    (S ^ d) (g i j) = (S ^ (i + (k + 1))) (g i j) := congrArg (fun n => (S ^ n) (g i j)) hd
    _ = (S ^ i) (S ((S ^ k) (g i j))) := by
      rw [pow_add, pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    _ = ε • g i (j + 1) := by
      rw [advance_inside S g d step i j k (by omega), hk, seam, map_smul]
      rw [advance_inside S g d step 0 (j + 1) i (by omega), zero_add]

end KomorebiLp.Seams
