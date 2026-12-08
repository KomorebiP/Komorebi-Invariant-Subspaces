import KomorebiLp.BinaryObservers

/-! Condition the primal reweighting estimate on a prescribed bottom branch. -/

namespace KomorebiLp.BottomObservers

open BinaryObservers
open scoped BigOperators

noncomputable def pairWeight (k : ℕ) (s : Path k × Bool) : ℝ := weight k s.1 / 2

theorem mean_pair (k : ℕ) (f : Path k × Bool → ℝ) :
    Fibers.mean (pairWeight k) f = avg k (fun s => (f (s, false) + f (s, true)) / 2) := by
  unfold Fibers.mean pairWeight avg
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fibers.mean]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairWeight_sum (k : ℕ) : ∑ s, pairWeight k s = 1 := by
  have h := mean_pair k (fun _ => 1)
  simp only [Fibers.mean, mul_one, one_add_one_eq_two, div_self (by norm_num : (2 : ℝ) ≠ 0),
    avg] at h
  simpa only [Fibers.mean, mul_one, weight_sum] using h

theorem right_mass_le (k : ℕ) (P : Path k × Bool → Prop) :
    Fibers.mass (weight k) (fun s => P (s, true)) ≤ 2 * Fibers.mass (pairWeight k) P := by
  classical
  let f (q : Path k × Bool) : ℝ := if P q then 1 else 0
  change avg k (fun s => f (s, true)) ≤ 2 * Fibers.mean (pairWeight k) f
  rw [mean_pair]
  have he : 2 * avg k (fun s => (f (s, false) + f (s, true)) / 2) =
      avg k (fun s => f (s, false) + f (s, true)) := by
    unfold avg
    rw [← Fibers.mean_mul]
    congr 1
    funext s
    ring
  rw [he]
  apply Fibers.mean_mono _ _ _ (fun s => (weight_pos k s).le)
  intro s
  have h : 0 ≤ f (s, false) := by unfold f; split_ifs <;> norm_num
  linarith

section Normed

variable {𝕜 : Type*} [RCLike 𝕜]
variable (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace 𝕜 (V n)]
variable (up : ∀ n, Bool → (V n →L[𝕜] V (n + 1)))

noncomputable def assemble (n k : ℕ) (f : Path k × Bool → V n) : V (n + 1 + k) :=
  reassemble V up (n + 1) k (fun s => join V up n (f (s, false)) (f (s, true)))

def restrict (n k : ℕ) (φ : V (n + 1 + k) →L[𝕜] 𝕜) (s : Path k × Bool) : V n →L[𝕜] 𝕜 :=
  (BinaryObservers.restrict V up (n + 1) k φ s.1).comp (up n s.2)

theorem pair_identity (n k : ℕ) (φ : V (n + 1 + k) →L[𝕜] 𝕜) (f : Path k × Bool → V n) :
    RCLike.re (φ (assemble V up n k f)) = Fibers.mean (pairWeight k) (fun s => RCLike.re (restrict V up n k φ s (f s))) := by
  rw [assemble, reassemble_pairing, mean_pair]
  congr 1
  funext s
  simp only [join, restrict, map_smul, map_add, smul_eq_mul, RCLike.re_ofReal_mul, ContinuousLinearMap.comp_apply]
  ring

theorem norm_identity (r : ℝ) (hjoin : ∀ n (x y : V n), ‖join V up n x y‖ ^ r =
      (‖x‖ ^ r + ‖y‖ ^ r) / 2) (n k : ℕ) (f : Path k × Bool → V n) :
    ‖assemble V up n k f‖ ^ r = Fibers.mean (pairWeight k) (fun s => ‖f s‖ ^ r) := by
  rw [assemble, reassemble_norm_pow V up r hjoin, mean_pair]
  congr 1
  funext s
  exact hjoin _ _ _

theorem bad_mass_right (r : ℝ) (hr : 1 ≤ r) (hjoin : ∀ n (x y : V n), ‖join V up n x y‖ ^ r =
      (‖x‖ ^ r + ‖y‖ ^ r) / 2) :
    ∃ η > (0 : ℝ), ∀ (n k : ℕ) (φ : V (n + 1 + k) →L[𝕜] 𝕜) (b : V n), ‖φ‖ ≤ 1 → ‖b‖ ≤ 1 →
      1 - η ≤ RCLike.re (φ (assemble V up n k (fun _ => b))) →
      Fibers.mass (weight k) (fun s => RCLike.re (restrict V up n k φ (s, true) b) ≤ 1 / 2) ≤ 1 / 8 := by
  obtain ⟨η, hη, hscalar⟩ := ScalarFiber.dual_bad_mass_of_weights r hr
  refine ⟨η, hη, fun n k φ b hφ hb hbpair => ?_⟩
  let z (s : Path k × Bool) := RCLike.re (restrict V up n k φ s b)
  have hmean : 1 - η ≤ Fibers.mean (pairWeight k) z := by
    rw [← pair_identity V up n k φ (fun _ => b)] at ⊢
    exact hbpair
  have hm := hscalar (Path k × Bool) (pairWeight k) z
    (fun s => div_nonneg (weight_pos k s.1).le (by norm_num)) (pairWeight_sum k) hmean
  have htest (a : Path k × Bool → ℝ) (ha : ∀ s, 0 ≤ a s) (_ : ∀ s, a s ≤ 1) :
      Fibers.mean (pairWeight k) (fun s => a s * z s) ≤ (Fibers.mean (pairWeight k) fun s => a s ^ r) ^ (1 / r) := by
    let f (s : Path k × Bool) := (a s : 𝕜) • b
    have hz : Fibers.mean (pairWeight k) (fun s => a s * z s) = RCLike.re (φ (assemble V up n k f)) := by
      rw [pair_identity]
      simp [f, z, map_smul, smul_eq_mul]
    have ht : ‖assemble V up n k f‖ ^ r ≤ Fibers.mean (pairWeight k) (fun s => a s ^ r) := by
      rw [norm_identity V up r hjoin]
      exact Fibers.mean_mono _ _ _ (fun s => div_nonneg (weight_pos k s.1).le (by norm_num)) fun s => by
        apply Real.rpow_le_rpow (norm_nonneg _) _ (by linarith)
        rw [show f s = (a s : 𝕜) • b by rfl, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ha s)]
        exact mul_le_of_le_one_right (ha s) hb
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) ht (by positivity : 0 ≤ 1 / r)
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) (by linarith : r ≠ 0), ← one_div] at h
    rw [hz]
    exact (RCLike.re_le_norm _).trans (((φ.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hφ)).trans h)
  have hbound := hm htest
  have hs := right_mass_le k (fun s => z s ≤ 1 / 2)
  exact hs.trans (by linarith)

end Normed

end KomorebiLp.BottomObservers
