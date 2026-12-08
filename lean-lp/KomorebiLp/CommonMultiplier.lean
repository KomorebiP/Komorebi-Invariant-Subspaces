import KomorebiLp.CommonSlots

/-! The multiplier built from a fixed real companion list is one real matrix. -/

namespace KomorebiLp.CommonMultiplier

open CommonMatrix CommonSlots DyadicLayout DyadicWiring OrderedBlocks
open scoped ENNReal BigOperators Polynomial

set_option maxHeartbeats 500000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}

theorem nilpotent_realAction (T : Matrix (Fin d) (Fin d) ℝ) (ht : T ^ d = 0) :
    realAction (𝕜 := 𝕜) (p := p) T ^ d = 0 := by
  rw [← map_pow, ht, map_zero]

theorem realAction_scalar (c : ℝ) :
    realAction (𝕜 := 𝕜) (p := p) (algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) c) =
      algebraMap 𝕜 (Coordinates 𝕜 p d →L[𝕜] Coordinates 𝕜 p d) (c : 𝕜) := by
  ext x i
  rw [realAction_apply, Finset.sum_eq_single i]
  · simp [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, PiLp.smul_apply]
  · intro j _ hj
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hj.symm]
  · simp

theorem realAction_evalReal (T : Matrix (Fin d) (Fin d) ℝ) (ht : T ^ d = 0) (r : Truncated.RingAt ℝ d) :
    realAction (𝕜 := 𝕜) (p := p) (Truncated.evaluate T ht r) =
      MultiplierBlock.evalReal (realAction T) (nilpotent_realAction T ht) r := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
  change realAction (Polynomial.aeval T q) =
    Truncated.evaluate (realAction T) (nilpotent_realAction T ht)
      (Truncated.extend (algebraMap ℝ 𝕜) d (AdjoinRoot.mk _ q))
  rw [Truncated.extend_mk]
  change realAction (Polynomial.aeval T q) = Polynomial.aeval (realAction T) (q.map (algebraMap ℝ 𝕜))
  simp only [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  apply RingHom.ext
  intro c
  exact realAction_scalar (𝕜 := 𝕜) (p := p) (d := d) c

noncomputable def matrix (T : Matrix (Fin d) (Fin d) ℝ) (ht : T ^ d = 0)
    (τ : ℝ) (mid : List OrderedBlocks.Block) {N : ℕ} (hN : N + 1 = size (withEndpoints mid)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Matrix (Fin d) (Fin d) ℝ) :=
  (Truncated.evaluate T ht).mapMatrix (Matrix.reindexRingEquiv _ (finCongr hN.symm)
    (OrderedBlocks.matrix (Truncated.scalar ℝ d) (Truncated.root ℝ d) τ (withEndpoints mid)))

theorem ordered_entries (hp : p ≠ ⊤) (T : Matrix (Fin d) (Fin d) ℝ)
    (ht : T ^ d = 0) (hd : 0 < d) (hnorm : ‖realAction (𝕜 := 𝕜) (p := p) T‖ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (mid : List OrderedBlocks.Block)
    (hsize : 2 * d ≤ size mid) (hsmall : ∀ b ∈ mid, ∀ w ∈ b.roots, ‖w‖ ≤ τ)
    (hproduct : (Polynomial.X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints mid)) - 1) :
    let m := MultiplierBlock.from_ordered hp (realAction (𝕜 := 𝕜) (p := p) T)
        (nilpotent_realAction (𝕜 := 𝕜) (p := p) T ht) hd hnorm hτ mid hsize hsmall hproduct
    ∀ (hN : m.N + 1 = size (withEndpoints mid)),
      m.entries = (realAction (𝕜 := 𝕜) (p := p)).mapMatrix (matrix T ht τ mid hN) := by
  intro m hN
  apply Matrix.ext
  intro i j
  let r := OrderedBlocks.matrix (Truncated.scalar ℝ d) (Truncated.root ℝ d) τ (withEndpoints mid)
      (Fin.cast hN i) (Fin.cast hN j)
  change MultiplierBlock.evalReal (realAction (𝕜 := 𝕜) (p := p) T)
    (nilpotent_realAction (𝕜 := 𝕜) (p := p) T ht) r = realAction (Truncated.evaluate T ht r)
  exact (realAction_evalReal (𝕜 := 𝕜) (p := p) T ht r).symm

theorem ordered_action (hp : p ≠ ⊤) (T : Matrix (Fin d) (Fin d) ℝ)
    (ht : T ^ d = 0) (hd : 0 < d) (hnorm : ‖realAction (𝕜 := 𝕜) (p := p) T‖ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (mid : List OrderedBlocks.Block)
    (hsize : 2 * d ≤ size mid) (hsmall : ∀ b ∈ mid, ∀ w ∈ b.roots, ‖w‖ ≤ τ)
    (hproduct : (Polynomial.X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints mid)) - 1) :
    let m := MultiplierBlock.from_ordered hp (realAction (𝕜 := 𝕜) (p := p) T)
        (nilpotent_realAction (𝕜 := 𝕜) (p := p) T ht) hd hnorm hτ mid hsize hsmall hproduct
    ∀ (hN : m.N + 1 = size (withEndpoints mid)) (hpos : 0 < m.N),
      conjugate (flatten hpos) m.Y = realAction (pack hpos (matrix T ht τ mid hN)) := by
  intro m hN hpos
  have he : m.Y = MatrixAction.ringHom m.entries := by
    ext x i
    rw [m.row, MatrixAction.ringHom_apply]
  rw [he, ordered_entries hp T ht hd hnorm hτ mid hsize hsmall hproduct hN, conjugate_slot_action]

end KomorebiLp.CommonMultiplier
