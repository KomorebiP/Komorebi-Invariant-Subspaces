import KomorebiLp.OrderedBlocks
import KomorebiLp.CyclicReach

/-! Padding and range control for the finite atomic successor. -/

namespace KomorebiLp.AtomicBlocks

open Polynomial Module OrderedBlocks

/-- Insert any number of zero multipliers between the two endpoints. The
characteristic-product cancellation is preserved. -/
theorem exists_padded_multipliers (d M : ℕ) (hd : 0 < d) (τ : ℝ) (hτ : 0 < τ) :
    ∃ middle : List OrderedBlocks.Block, M ≤ OrderedBlocks.size middle ∧
      2 * d ≤ OrderedBlocks.size middle ∧
      (∀ b ∈ middle, ∀ w ∈ b.roots, ‖w‖ ≤ τ) ∧
      (X : ℂ[X]) ^ d ∣ OrderedBlocks.reciprocalProduct
        (OrderedBlocks.roots (OrderedBlocks.withEndpoints middle)) - 1 := by
  obtain ⟨middle, hsize, hsmall, hcancel⟩ := exists_ordered_multipliers d hd τ hτ
  let zeros := List.replicate M (Block.real 0)
  refine ⟨zeros ++ middle, ?_, ?_, ?_, ?_⟩
  · rw [size_append, size_padding]
    omega
  · rw [size_append, size_padding]
    omega
  · intro b hb w hw
    rcases List.mem_append.mp hb with hz | hm
    · have hb : b = Block.real 0 := List.eq_of_mem_replicate hz
      subst b
      have h : w = 0 := by simpa [Block.roots] using hw
      simpa [h] using hτ.le
    · exact hsmall b hm w hw
  · have hsame : reciprocalProduct (roots (withEndpoints (zeros ++ middle))) =
        reciprocalProduct (roots (withEndpoints middle)) := by
      simp only [withEndpoints, OrderedBlocks.roots, roots_append, reciprocalProduct_add]
      dsimp only [zeros]
      rw [reciprocalProduct_padding, one_mul]
    rwa [hsame]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a single nilpotent chain of length `n`, a vector killed by the `k`-th
power lies in the range of the `r`-th power whenever `r+k ≤ n`. -/
theorem mem_power_range_of_killed {n k r : ℕ} (T : E →L[𝕜] E) (hn : T ^ n = 0)
    (e : E) (basis : Basis (Fin n) 𝕜 E) (hb : ∀ i, basis i = (T ^ i.val) e)
    (hrk : k + r ≤ n) {v : E} (hv : (T ^ k) v = 0) :
    ∃ u, (T ^ r) u = v := by
  obtain ⟨q, hq⟩ := CyclicReach.exists_eval T hn e basis hb v
  have hzero : aeval T (X ^ k * q) e = 0 := by
    rw [map_mul, map_pow, aeval_X, mul_apply_eq_comp, hq, hv]
  have hdvd := (CyclicReach.evaluate_zero_iff T hn e basis hb _).mp hzero
  have hkr : (X : 𝕜[X]) ^ (k + r) ∣ X ^ k * q := (pow_dvd_pow _ hrk).trans hdvd
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)] at hkr
  obtain ⟨g, hg⟩ := hkr
  refine ⟨aeval T g e, ?_⟩
  rw [← hq, hg, map_mul, map_pow, aeval_X, mul_apply_eq_comp]

end KomorebiLp.AtomicBlocks

#print axioms KomorebiLp.AtomicBlocks.exists_padded_multipliers
#print axioms KomorebiLp.AtomicBlocks.mem_power_range_of_killed
