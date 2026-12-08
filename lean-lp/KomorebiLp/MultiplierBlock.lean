import KomorebiLp.OrderedRows
import KomorebiLp.Banded

/-! The finite real multiplier block, acting over either scalar field. -/

namespace KomorebiLp.MultiplierBlock

open SlotOperators OrderedBlocks
open scoped ENNReal BigOperators Polynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}

noncomputable def evalReal (t : E →L[𝕜] E) (ht : t ^ d = 0) :
    Truncated.RingAt ℝ d →+* (E →L[𝕜] E) :=
  (Truncated.evaluate (K := 𝕜) t ht).comp (Truncated.extend (algebraMap ℝ 𝕜) d)

@[simp] theorem evalReal_scalar (t : E →L[𝕜] E) (ht : t ^ d = 0) (a : ℝ) :
    evalReal t ht (Truncated.scalar ℝ d a) = (a : 𝕜) • 1 := by
  simp [evalReal, Algebra.algebraMap_eq_smul_one]

@[simp] theorem evalReal_root (t : E →L[𝕜] E) (ht : t ^ d = 0) :
    evalReal t ht (Truncated.root ℝ d) = t := by simp [evalReal]

theorem norm_evalReal_scalar (t : E →L[𝕜] E) (ht : t ^ d = 0) (a : ℝ) :
    ‖evalReal t ht (Truncated.scalar ℝ d a)‖ ≤ |a| := by
  rw [evalReal_scalar, norm_smul, RCLike.norm_ofReal]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans_eq (mul_one _)

private theorem root_mem_block (bs : List OrderedBlocks.Block) (w : ℂ)
    (hw : w ∈ OrderedBlocks.roots bs) : ∃ b ∈ bs, w ∈ b.roots := by
  induction bs with
  | nil => simp [OrderedBlocks.roots] at hw
  | cons b bs ih =>
    rcases Multiset.mem_add.mp hw with hw | hw
    · exact ⟨b, List.mem_cons_self, hw⟩
    · obtain ⟨c, hc, hw⟩ := ih hw
      exact ⟨c, List.mem_cons_of_mem _ hc, hw⟩

structure Multiplier (t : E →L[𝕜] E) (d : ℕ) (τ : ℝ) where
  N : ℕ
  enough : 2 * d ≤ N
  Y : Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E
  entries : Matrix (Fin (N + 1)) (Fin (N + 1)) (E →L[𝕜] E)
  row : ∀ v i, Y v i = ∑ j, entries i j (v j)
  below : ∀ (i j : Fin (N + 1)), j.val < i.val →
    entries i j = if j.val + 1 = i.val then (τ : 𝕜) • 1 else 0
  nilpotent : Y ^ (N + 1) = 0
  commute : Commute (replicate t) Y
  near : ‖Y - diag (Wiring.endpointEntry t)‖ ≤ 3 * τ
  first : ∀ v, Y v 0 = -(t (v 0))
  last : ∀ v, Y (PiLp.single p (Fin.last N) v) = PiLp.single p (Fin.last N) (t v)

/-- Interpret a single ordered real companion list in a chosen scalar geometry. -/
noncomputable def from_ordered (hp : p ≠ ⊤) (t : E →L[𝕜] E) (ht : t ^ d = 0) (_hd : 0 < d)
    (htnorm : ‖t‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) (mid : List OrderedBlocks.Block)
    (hsize : 2 * d ≤ size mid) (hsmall : ∀ b ∈ mid, ∀ w ∈ b.roots, ‖w‖ ≤ τ)
    (hproduct : (Polynomial.X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints mid)) - 1) :
    Multiplier (p := p) t d τ := by
  let R := Truncated.RingAt ℝ d
  let r := Truncated.scalar ℝ d
  let x := Truncated.root ℝ d
  let ev := evalReal t ht
  let bs := withEndpoints mid
  let N := size bs - 1
  have hN : N + 1 = size bs := by
    have hs : size bs = size mid + 2 := withEndpoints_size mid
    dsimp [N]
    omega
  have hNpos : 0 < N := by have hs := withEndpoints_size mid; change size bs = _ at hs; omega
  have hEnough : 2 * d ≤ N := by have hs := withEndpoints_size mid; change size bs = _ at hs; omega
  let A₀ : Matrix (Fin (size bs)) (Fin (size bs)) R := matrix r x τ bs
  let e := finCongr hN.symm
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) (E →L[𝕜] E) :=
    ev.mapMatrix (Matrix.reindexRingEquiv R e A₀)
  have hA (i j : Fin (N + 1)) :
      A i j = ev (matrix r x τ bs (Fin.cast hN i) (Fin.cast hN j)) := rfl
  let Y : Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E := MatrixAction.ringHom A
  have hlow (i j : Fin (N + 1)) (h : j.val < i.val) :
      A i j = if j.val + 1 = i.val then (τ : 𝕜) • 1 else 0 := by
    rw [hA, matrix_lower r x τ bs (Fin.cast hN i) (Fin.cast hN j) h]
    by_cases he : j.val + 1 = i.val <;> simp [he, ev, r]
  have hhigh (i j : Fin (N + 1)) (h : i.val + 1 < j.val) : A i j = 0 := by
    rw [hA, matrix_far_upper r x τ bs (Fin.cast hN i) (Fin.cast hN j) h, map_zero]
  have hwire : Y = Wiring.assembled (fun i => A i i) (Banded.upper A) (τ : 𝕜) :=
    Banded.action_eq A (τ : 𝕜) hlow hhigh
  have hcomm (i j : Fin (N + 1)) : Commute t (A i j) := by
    rw [hA, ← evalReal_root t ht]
    exact (Commute.all x _).map ev
  have hfirst (j : Fin (N + 1)) : A 0 j = if j.val = 0 then -t else 0 := by
    have hzero : Fin.cast hN (0 : Fin (N + 1)) =
        (0 : Fin (size (Block.real (-1) :: (mid ++ [Block.real 1])))) := Fin.ext rfl
    rw [hA, hzero]
    change ev (matrix r x τ (.real (-1) :: (mid ++ [.real 1])) 0 (Fin.cast hN j)) = _
    rw [OrderedBlocks.first_row]
    change ev (if j.val = 0 then r (-1) * x else 0) = _
    by_cases h : j.val = 0 <;> simp [h, ev, r, x]
  have hend (i : Fin (N + 1)) : A i (Fin.last N) = if i = Fin.last N then t else 0 := by
    rw [hA]
    change ev (matrix r x τ ((.real (-1) :: mid) ++ [.real 1])
      (Fin.cast hN i) (Fin.cast hN (Fin.last N))) = _
    rw [OrderedBlocks.last_column _ _ _ _ _ _ _ hN]
    change ev (if Fin.cast hN i = Fin.cast hN (Fin.last N) then r 1 * x else 0) = _
    by_cases h : i = Fin.last N
    · simp [h, ev, r, x]
    · have hcast : Fin.cast hN i ≠ Fin.cast hN (Fin.last N) := fun he =>
        h (Fin.ext (congrArg (fun j : Fin (size bs) => j.val) he))
      rw [ite_eq_right hcast, ite_eq_right h, map_zero]
  have hmid (i : Fin (N + 1)) (h₀ : i ≠ 0) (h₁ : i ≠ Fin.last N) :
      ‖A i i‖ ≤ τ := by
    obtain ⟨w, hw, he⟩ := interior_diagonal r x τ mid (Fin.cast hN i)
      (show 0 < i.val from Fin.pos_iff_ne_zero.mpr h₀)
      (by have hh := Fin.val_lt_last h₁; change i.val + 1 < size bs; omega)
    have ha := (RCLike.abs_re_le_norm w).trans (by
      obtain ⟨b, hb, hw⟩ := root_mem_block mid w hw
      exact hsmall b hb w hw)
    rw [hA, he, map_mul]
    exact (norm_mul_le _ _).trans (by
      have hh := (norm_evalReal_scalar t ht w.re).trans ha
      have hxt : ev x = t := evalReal_root t ht
      rw [hxt]
      exact (mul_le_mul hh htnorm (norm_nonneg _) hτ.le).trans_eq (mul_one _))
  have himag (w : ℂ) (hw : w ∈ roots bs) : |w.im| ≤ τ := by
    rw [show bs = .real (-1) :: (mid ++ [.real 1]) from rfl, roots, roots_append] at hw
    rcases Multiset.mem_add.mp hw with hw | hw
    · have e : w = -1 := by simpa [Block.roots] using hw
      simpa [e] using hτ.le
    · rcases Multiset.mem_add.mp hw with hw | hw
      · obtain ⟨b, hb, he⟩ := root_mem_block mid w hw
        exact (RCLike.abs_im_le_norm w).trans (hsmall b hb w he)
      · have e : w = 1 := by simpa [roots, Block.roots] using hw
        simpa [e] using hτ.le
  have hup (i : Fin (N + 1)) : ‖Banded.upper A i‖ ≤ τ := by
    by_cases hi : i = Fin.last N
    · simpa [Banded.upper, hi] using hτ.le
    rw [Banded.upper, ite_eq_right hi, hA]
    rcases superdiagonal_entry r x τ bs (Fin.cast hN i) (Fin.cast hN (finRotate (N + 1) i))
      (coe_finRotate_of_ne_last hi).symm with hzero | ⟨w, hw, he⟩
    · rw [hzero, map_zero, norm_zero]; exact hτ.le
    rw [he, map_neg, norm_neg, map_mul, map_mul, map_pow, map_pow]
    have ha := (norm_evalReal_scalar t ht w.im).trans (himag w hw)
    have hb : ‖ev x‖ ≤ 1 := by simpa [ev, x] using htnorm
    have hc : ‖ev (r τ⁻¹)‖ ≤ τ⁻¹ := by
      have hh := norm_evalReal_scalar t ht τ⁻¹
      rw [abs_of_pos (inv_pos.mpr hτ)] at hh
      exact hh
    have hsq (a : E →L[𝕜] E) : ‖a ^ 2‖ ≤ ‖a‖ ^ 2 := by
      simpa only [pow_two] using norm_mul_le a a
    calc
      _ ≤ (‖ev (r w.im)‖ ^ 2 * ‖ev x‖ ^ 2) * ‖ev (r τ⁻¹)‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul (hsq _) (hsq _)
            (norm_nonneg _) (by positivity))) (norm_nonneg _))
      _ ≤ (τ ^ 2 * 1 ^ 2) * τ⁻¹ := by gcongr
      _ = τ := by field_simp
  have hdiag (i : Fin (N + 1)) : ‖A i i - Wiring.endpointEntry t i‖ ≤ τ := by
    by_cases hi : i = 0
    · rw [hi, hfirst]; simpa [Wiring.endpointEntry] using hτ.le
    by_cases hj : i = Fin.last N
    · rw [hj] at hi ⊢
      rw [hend]; simpa [Wiring.endpointEntry, hi] using hτ.le
    simpa [Wiring.endpointEntry, hi, hj] using hmid i hi hj
  refine ⟨N, hEnough, Y, A, MatrixAction.ringHom_apply A, hlow, ?_, ?_, ?_, ?_, ?_⟩
  · have hnil := nilpotent_truncated mid d τ hτ.ne' hproduct
    let G := (MatrixAction.ringHom (p := p)).comp (ev.mapMatrix.comp (Matrix.reindexRingEquiv R e).toRingHom)
    have hg := congrArg G hnil
    rw [map_pow, map_zero] at hg
    change Y ^ size bs = 0 at hg
    exact (congrArg (fun j : ℕ => Y ^ j) hN).trans hg
  · rw [hwire]
    apply Wiring.commute_replicate t _ _ _ (fun i => hcomm i i)
    intro i
    by_cases hi : i = Fin.last N
    · simp [Banded.upper, hi]
    · simpa [Banded.upper, hi] using hcomm i (finRotate (N + 1) i)
  · rw [hwire]
    exact Wiring.norm_gap hp t _ _ _ hτ.le (by simp [abs_of_pos hτ]) hdiag hup
  · rw [hwire]
    intro v
    apply Wiring.first_row t _ _ _ (by simp [hfirst]) _ v
    by_cases h : (0 : Fin (N + 1)) = Fin.last N
    · simp [Banded.upper, h]
    · have he : (finRotate (N + 1) 0).val ≠ 0 := by
        rw [coe_finRotate_of_ne_last h]
        simp
      rw [Banded.upper, ite_eq_right h, hfirst, ite_eq_right he]
  · rw [hwire]
    intro v
    apply Wiring.last_slot t _ _ _ (by simp [hend]) _ v
    intro i hi
    by_cases h : i = Fin.last N
    · simp [Banded.upper, h]
    · simp [Banded.upper, h, hi, hend]

/-- The ordered real companion list gives the required multiplier on actual ℓᵖ slots. -/
theorem exists_multiplier (hp : p ≠ ⊤) (t : E →L[𝕜] E) (ht : t ^ d = 0) (hd : 0 < d)
    (htnorm : ‖t‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) : Nonempty (Multiplier (p := p) t d τ) := by
  obtain ⟨mid, hsize, hsmall, hproduct⟩ := exists_ordered_multipliers d hd τ hτ
  exact ⟨from_ordered hp t ht hd htnorm hτ mid hsize hsmall hproduct⟩

end KomorebiLp.MultiplierBlock
