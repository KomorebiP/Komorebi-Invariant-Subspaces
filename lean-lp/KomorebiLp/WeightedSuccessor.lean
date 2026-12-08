import KomorebiLp.PositiveCompanion.Cells
import KomorebiLp.CommonMatrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Module

/-! Endpoint matrix estimates for the weighted positive successor. -/

namespace KomorebiLp.WeightedSuccessor

open PositiveCompanion Polynomial
open scoped BigOperators ComplexOrder

variable {d D : ℕ}

/-- A common bound in the row-sum norm and the weighted column-sum norm. -/
def Bound (w : Fin d → ℝ) (A : MatrixOp d) (r : ℝ) : Prop :=
  0 ≤ r ∧
  (∀ i, ∑ j, ‖entry A i j‖ ≤ r) ∧
  (∀ j, ∑ i, w i * ‖entry A i j‖ ≤ r * w j)

theorem entry_add (A B : MatrixOp d) (i j : Fin d) :
    entry (A + B) i j = entry A i j + entry B i j := rfl

theorem entry_sub (A B : MatrixOp d) (i j : Fin d) :
    entry (A - B) i j = entry A i j - entry B i j := rfl

theorem entry_smul (c : ℂ) (A : MatrixOp d) (i j : Fin d) :
    entry (c • A) i j = c * entry A i j := rfl

theorem Bound.mono {w : Fin d → ℝ} {A : MatrixOp d} {r s : ℝ}
    (h : Bound w A r) (hw : ∀ i, 0 ≤ w i) (hrs : r ≤ s) : Bound w A s :=
  ⟨h.1.trans hrs, fun i => (h.2.1 i).trans hrs,
    fun j => (h.2.2 j).trans (mul_le_mul_of_nonneg_right hrs (hw j))⟩

theorem Bound.add {w : Fin d → ℝ} {A B : MatrixOp d} {r s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : Bound w A r) (hb : Bound w B s) : Bound w (A + B) (r + s) := by
  refine ⟨add_nonneg ha.1 hb.1, fun i => ?_, fun j => ?_⟩
  · simp only [entry_add]
    calc
      _ ≤ ∑ j, (‖entry A i j‖ + ‖entry B i j‖) :=
        Finset.sum_le_sum fun j _ => norm_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (ha.2.1 i) (hb.2.1 i)
  · simp only [entry_add]
    calc
      _ ≤ ∑ i, (w i * ‖entry A i j‖ + w i * ‖entry B i j‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add (ha.2.2 j) (hb.2.2 j)

theorem Bound.smul {w : Fin d → ℝ} {A : MatrixOp d} {r : ℝ}
    (h : Bound w A r) (c : ℂ) : Bound w (c • A) (‖c‖ * r) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun i => ?_, fun j => ?_⟩
  · simp only [entry_smul, norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.1 i) (norm_nonneg _)
  · simp only [entry_smul, norm_mul, mul_left_comm (w _) ‖c‖, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2 j) (norm_nonneg _)

theorem entry_norm_le (A : MatrixOp d) (i j : Fin d) : ‖entry A i j‖ ≤ ‖A‖ := by
  apply (PiLp.norm_apply_le (A (basisVector j)) i).trans
  simpa [basisVector, EuclideanSpace.single, PiLp.norm_single] using A.le_opNorm (basisVector j)

theorem Bound.opNorm_le {w : Fin d → ℝ} {A : MatrixOp d} {r : ℝ}
    (h : Bound w A r) : ‖A‖ ≤ d * r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [h.1])
  intro x
  calc
    ‖A x‖ ≤ ∑ i, ‖A x i‖ := CommonMatrix.raw_norm_le_sum (p := 2) (A x)
    _ ≤ ∑ i : Fin d, r * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [apply_eq_sum_entry]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ ∑ j, ‖x‖ * ‖entry A i j‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x j) (norm_nonneg _)
        _ ≤ _ := by
          rw [← Finset.mul_sum, mul_comm r]
          exact mul_le_mul_of_nonneg_left (h.2.1 i) (norm_nonneg _)
    _ = _ := by simp [Fintype.card_fin, mul_assoc]

private theorem rpow_sum_le_of_subprobability (a x : Fin d → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, a i ≤ 1) :
    (∑ i, a i * x i) ^ p ≤ ∑ i, a i * x i ^ p := by
  let u : Option (Fin d) → ℝ := fun i => i.elim (1 - ∑ j, a j) a
  let y : Option (Fin d) → ℝ := fun i => i.elim 0 x
  have hu (i : Option (Fin d)) : 0 ≤ u i := by
    cases i with
    | none => exact sub_nonneg.mpr hs
    | some i => exact ha i
  have hsum : ∑ i, u i = 1 := by simp [Fintype.sum_option, u]
  have hy (i : Option (Fin d)) : y i ∈ Set.Ici 0 := by
    cases i with
    | none => exact (le_rfl : (0 : ℝ) ≤ 0)
    | some i => exact hx i
  have hj := (convexOn_rpow hp).map_sum_le (t := Finset.univ)
    (w := u) (p := y) (fun i _ => hu i) hsum (fun i _ => hy i)
  simpa [Fintype.sum_option, u, y, smul_eq_mul, Real.zero_rpow (by linarith : p ≠ 0)] using hj

/-- One common endpoint contraction bound gives the finite weighted \(p\)-power
estimate for every real exponent \(p\geq1\). -/
theorem Bound.weighted_rpow_le {w : Fin d → ℝ} {A : MatrixOp d}
    (hw : ∀ i, 0 ≤ w i) (h : Bound w A 1) (x : K d) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, w i * ‖A x i‖ ^ p ≤ ∑ i, w i * ‖x i‖ ^ p := by
  calc
    _ ≤ ∑ i, w i * (∑ j, ‖entry A i j‖ * ‖x j‖ ^ p) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hsum : ‖A x i‖ ≤ ∑ j, ‖entry A i j‖ * ‖x j‖ := by
        rw [apply_eq_sum_entry]
        simpa only [norm_mul, mul_comm] using norm_sum_le Finset.univ (fun j => x j * entry A i j)
      exact (Real.rpow_le_rpow (norm_nonneg _) hsum (by linarith)).trans
        (rpow_sum_le_of_subprobability _ _ hp (fun j => norm_nonneg _) (fun j => norm_nonneg _)
          (h.2.1 i))
    _ = ∑ j, (∑ i, w i * ‖entry A i j‖) * ‖x j‖ ^ p := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using h.2.2 j)
        (Real.rpow_nonneg (norm_nonneg _) _)

/-- Fixed weights give a uniform comparison with the Euclidean operator norm.
The constant is selected before selecting the perturbation. -/
theorem exists_opNorm_comparison (w : Fin d → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : MatrixOp d, Bound w A (C * ‖A‖) := by
  let s := ∑ i, w i
  let t := ∑ j, (w j)⁻¹
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (hw i).le
  have ht : 0 ≤ t := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hw j).le
  let C : ℝ := d + 1 + s * t
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun A => ⟨by positivity, fun i => ?_, fun j => ?_⟩⟩
  · calc
      _ ≤ ∑ _j : Fin d, ‖A‖ := Finset.sum_le_sum fun j _ => entry_norm_le A i j
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hs ht]) (norm_nonneg _)
  · have hinv : (w j)⁻¹ ≤ t := Finset.single_le_sum
      (f := fun k => (w k)⁻¹) (fun k _ => inv_nonneg.mpr (hw k).le) (Finset.mem_univ j)
    have hwC : s ≤ C * w j := by
      have hi := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv hs) (hw j).le
      rw [mul_assoc, inv_mul_cancel₀ (hw j).ne', mul_one] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) d]) (hw j).le)
    calc
      _ ≤ ∑ i, w i * ‖A‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entry_norm_le A i j) (hw i).le
      _ = s * ‖A‖ := (Finset.sum_mul ..).symm
      _ ≤ (C * w j) * ‖A‖ := mul_le_mul_of_nonneg_right hwC (norm_nonneg _)
      _ = _ := by ring

private def copyEmbedding (d : ℕ) (b : Bool) : Fin d ↪ Fin (stepDim d) :=
  ⟨fun i => slotIndex d (.inl (i,b)), fun _ _ h => by
    have hh := (slotIndex d).injective h
    simpa using hh⟩

@[simp] private theorem copyEmbedding_apply (b : Bool) (i : Fin d) :
    copyEmbedding d b i = slotIndex d (.inl (i,b)) := rfl

private theorem copy_map (b : Bool) :
    (standardCopies d).J b = coordMap (copyEmbedding d b) := by
  cases b
  · rfl
  · change coordMap (standardCopies d).plus = _
    exact congrArg coordMap (Function.Embedding.ext fun i => (slot_plus d i).symm)

theorem copy_entry (A B : MatrixOp d) (i j : Fin d) (a b : Bool) :
    entry ((standardCopies d).dualBlock A B)
      (slotIndex d (.inl (i,a))) (slotIndex d (.inl (j,b))) =
    if a = b then entry (if b then B else A) i j else 0 := by
  let c := standardCopies d
  have hvec : basisVector (slotIndex d (.inl (j,b))) = c.J b (basisVector j) := by
    rw [copy_map, coordMap_basis]
    rfl
  have hact : c.dualBlock A B (c.J b (basisVector j)) = c.J b ((if b then B else A) (basisVector j)) := by
    have hminus := DFunLike.congr_fun (copies_cross c false b) (basisVector j)
    have hplus := DFunLike.congr_fun (copies_cross c true b) (basisVector j)
    change (c.J false).adjoint (c.J b (basisVector j)) = _ at hminus
    change (c.J true).adjoint (c.J b (basisVector j)) = _ at hplus
    change c.J false (A ((c.J false).adjoint (c.J b (basisVector j)))) +
      c.J true (B ((c.J true).adjoint (c.J b (basisVector j)))) = _
    rw [hminus, hplus]
    cases b <;> simp
  change (c.dualBlock A B (basisVector (slotIndex d (.inl (j,b)))))
    (slotIndex d (.inl (i,a))) = _
  rw [hvec, hact, copy_map, coordMap_push]
  cases a <;> cases b <;> simp [entry, (slotIndex d).injective.eq_iff]

theorem fresh_row (A B : MatrixOp d) (i : FreshSlot d) (j : Fin (stepDim d)) :
    entry ((standardCopies d).dualBlock A B) (slotIndex d (.inr i)) j = 0 := by
  have hf (b : Bool) (x : K d) : (standardCopies d).J b x (slotIndex d (.inr i)) = 0 := by
    rw [copy_map, coordMap_push]
    simp [(slotIndex d).injective.eq_iff]
  change ((standardCopies d).J false (A (((standardCopies d).J false).adjoint
    (basisVector j))) + (standardCopies d).J true (B (((standardCopies d).J true).adjoint
    (basisVector j)))) (slotIndex d (.inr i)) = 0
  rw [PiLp.add_apply, hf, hf, add_zero]

theorem fresh_col (A B : MatrixOp d) (i : Fin (stepDim d)) (j : FreshSlot d) :
    entry ((standardCopies d).dualBlock A B) i (slotIndex d (.inr j)) = 0 := by
  have hf (b : Bool) :
      ((standardCopies d).J b).adjoint (basisVector (slotIndex d (.inr j))) = 0 := by
    apply PiLp.ext
    intro k
    rw [copy_map, coordMap_pull]
    simp [basisVector, EuclideanSpace.single,
      (slotIndex d).injective.eq_iff]
  change ((standardCopies d).J false (A (((standardCopies d).J false).adjoint
    (basisVector (slotIndex d (.inr j))))) +
    (standardCopies d).J true (B (((standardCopies d).J true).adjoint
    (basisVector (slotIndex d (.inr j)))))) i = 0
  rw [hf, hf]
  simp

/-- The two equal halves preserve each block's endpoint bound. Auxiliary coordinates carry zero. -/
theorem bound_dualBlock {w : Fin d → ℝ} {v : Fin (stepDim d) → ℝ}
    {A B : MatrixOp d} {r : ℝ} (hv : ∀ i, 0 ≤ v i)
    (half : ∀ i b, v (slotIndex d (.inl (i,b))) = w i / 2)
    (hA : Bound w A r) (hB : Bound w B r) :
    Bound v ((standardCopies d).dualBlock A B) r := by
  refine ⟨hA.1, ?_, ?_⟩
  · intro i
    obtain ⟨a, rfl⟩ := (slotIndex d).surjective i
    cases a with
    | inr a => simpa [fresh_row] using hA.1
    | inl a =>
      obtain ⟨i, b⟩ := a
      rw [← (slotIndex d).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
      cases b
      · simpa [copy_entry, fresh_col, Fintype.sum_bool] using hA.2.1 i
      · simpa [copy_entry, fresh_col, Fintype.sum_bool] using hB.2.1 i
  · intro j
    obtain ⟨a, rfl⟩ := (slotIndex d).surjective j
    cases a with
    | inr a => simpa [fresh_col] using mul_nonneg hA.1 (hv (slotIndex d (.inr a)))
    | inl a =>
      obtain ⟨j, b⟩ := a
      rw [← (slotIndex d).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, half]
      cases b
      · simpa [copy_entry, fresh_row, Fintype.sum_bool, half, div_mul_eq_mul_div,
          ← Finset.sum_div, ← mul_div_assoc] using div_le_div_of_nonneg_right (hA.2.2 j)
          (by norm_num : (0 : ℝ) ≤ 2)
      · simpa [copy_entry, fresh_row, Fintype.sum_bool, half, div_mul_eq_mul_div,
          ← Finset.sum_div, ← mul_div_assoc] using div_le_div_of_nonneg_right (hB.2.2 j)
          (by norm_num : (0 : ℝ) ≤ 2)

theorem dualBlock_smul (c : Copies d D) (a : ℂ) (A B : MatrixOp d) :
    c.dualBlock (a • A) (a • B) = a • c.dualBlock A B := by
  apply ContinuousLinearMap.ext
  intro x
  simp [Copies.dualBlock, corner, smul_add]

theorem squareIdeal_smul_le (c : ℂ) (t : MatrixOp d) :
    squareIdeal (c • t) ≤ squareIdeal t := by
  intro A hA
  rcases hA with ⟨q, hq⟩
  change (c • t) ^ 2 * aeval (c • t) q = A at hq
  refine ⟨C c ^ 2 * q.comp (C c * X), ?_⟩
  change t ^ 2 * aeval t (C c ^ 2 * q.comp (C c * X)) = A
  have hcomp : (X ^ 2 * q).comp (C c * X) =
      X ^ 2 * (C c ^ 2 * q.comp (C c * X)) := by
    rw [mul_comp, pow_comp, X_comp, mul_pow]
    ring
  have he : aeval t (C c * X) = c • t := by simp [Algebra.smul_def]
  have hq' : aeval (c • t) (X ^ 2 * q) = A := by
    simpa only [map_mul, map_pow, aeval_X] using hq
  have hval := congrArg (aeval t) hcomp
  rw [aeval_comp, he, hq'] at hval
  simpa only [map_mul, map_pow, aeval_X] using hval.symm

theorem squareIdeal_smul_eq (c : ℂ) (hc : c ≠ 0) (t : MatrixOp d) :
    squareIdeal (c • t) = squareIdeal t := by
  apply le_antisymm (squareIdeal_smul_le c t)
  simpa only [inv_smul_smul₀ hc] using squareIdeal_smul_le c⁻¹ (c • t)

theorem Triangular.smul_pos {t : MatrixOp d} (ht : Triangular t) (a : ℝ) (ha : 0 < a) :
    Triangular ((a : ℂ) • t) := by
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [entry_smul]
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp (ht.nonnegative i j)
    rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, ← hi]
    simp [mul_nonneg ha.le hr]
  · rw [entry_smul, ht.lower i j hij, mul_zero]
  · rw [entry_smul]
    obtain ⟨hr, hi⟩ := Complex.pos_iff.mp (ht.subdiagonal i j hij)
    rw [Complex.pos_iff, Complex.mul_re, Complex.mul_im, ← hi]
    simp [mul_pos ha hr]

/-- Transfer the two-copy construction from the Euclidean norm to fixed positive
weights. The weighted comparison is chosen before applying the finite construction. -/
theorem exists_weighted_split {t : MatrixOp d} (ht : Triangular t)
    {w : Fin d → ℝ} {v : Fin (stepDim d) → ℝ} {r δ γ : ℝ}
    (hv : ∀ i, 0 < v i)
    (half : ∀ i b, v (slotIndex d (.inl (i,b))) = w i / 2)
    (htw : Bound w t r) (hr : r < 1) (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ S : MatrixOp (stepDim d), Triangular S ∧
      Bound v (S - (standardCopies d).alpha t) δ ∧
      (∃ R < 1, Bound v S R) ∧
      ∀ A B : MatrixOp d, A ∈ squareIdeal t → B ∈ squareIdeal t →
        Bound w A 1 → Bound w B 1 →
        ∃ G ∈ squareIdeal S, Bound v G 1 ∧
          Bound v (G - (standardCopies d).dualBlock A B) γ := by
  let c := standardCopies d
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_opNorm_comparison v hv
  let a : ℝ := 1 + ‖t‖
  let b : ℝ := (d : ℝ) + 1
  let e : ℝ := min δ ((1 - r) / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have he : 0 < e := lt_min hδ (by linarith)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  let t' := (a⁻¹ : ℝ) • t
  have ht' : Triangular t' := by
    change Triangular ((↑(a⁻¹) : ℂ) • t)
    exact Triangular.smul_pos ht _ (inv_pos.mpr ha)
  have hnormt' : ‖t'‖ < 1 := by
    rw [show t' = (a⁻¹ : ℝ) • t from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
    exact (div_lt_one ha).mpr (by dsimp [a]; linarith)
  obtain ⟨η, _, κ, _, μ, hstep⟩ :=
    standard_step ht' hnormt'
      (show 0 < e / (C₀ * a) by positivity)
      (show 0 < γ / (2 * C₀ * b) by positivity)
  let S' := perturbed t' η κ
  let S : MatrixOp (stepDim d) := (a : ℂ) • S'
  have ht_eq : (a : ℂ) • t' = t := by
    change (a : ℂ) • ((↑(a⁻¹) : ℂ) • t) = t
    rw [Complex.ofReal_inv, smul_inv_smul₀ haC]
  have herror_eq : (a : ℂ) • (S' - c.alpha t') = S - c.alpha t := by
    rw [smul_sub]
    change S - (a : ℂ) • c.dualBlock t' t' = S - c.dualBlock t t
    rw [← dualBlock_smul, ht_eq]
  have hclose : Bound v (S - c.alpha t) e := by
    apply (hcomp _).mono (fun i => (hv i).le)
    rw [← herror_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hnorm : ‖S' - c.alpha t'‖ ≤ e / (C₀ * a) := hstep.close
    rw [← mul_assoc]
    simpa only [mul_comm (C₀ * a)] using
      (le_div_iff₀ (by positivity : 0 < C₀ * a)).mp hnorm
  have hS : Bound v S (r + e) := by
    have hd : Bound v (c.alpha t) r := bound_dualBlock (fun i => (hv i).le) half htw htw
    have hsum := hd.add (fun i => (hv i).le) hclose
    rwa [show c.alpha t + (S - c.alpha t) = S by abel] at hsum
  refine ⟨S, Triangular.smul_pos hstep.triangular a ha,
    hclose.mono (fun i => (hv i).le) (min_le_left _ _),
    ⟨r + e, by have hh := min_le_right δ ((1 - r) / 2); linarith, hS⟩, ?_⟩
  intro A B hA hB hAw hBw
  let A' : MatrixOp d := (↑(b⁻¹) : ℂ) • A
  let B' : MatrixOp d := (↑(b⁻¹) : ℂ) • B
  have htide : squareIdeal t' = squareIdeal t := by
    change squareIdeal ((↑(a⁻¹) : ℂ) • t) = _
    rw [squareIdeal_smul_eq _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero ha.ne'))]
  have hsmall (X : MatrixOp d) (hX : Bound w X 1) :
      ‖(↑(b⁻¹) : ℂ) • X‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), inv_mul_eq_div]
    apply (div_le_one hb).mpr
    exact hX.opNorm_le.trans (by dsimp [b]; linarith)
  obtain ⟨G', hGi, hGe⟩ := hstep.lift A'
    ⟨hsmall A hAw, htide.symm ▸ (squareIdeal t).smul_mem _ hA⟩ B'
    ⟨hsmall B hBw, htide.symm ▸ (squareIdeal t).smul_mem _ hB⟩
  let G₀ : MatrixOp (stepDim d) := (b : ℂ) • G'
  let X := c.dualBlock A B
  have hXi : Bound v X 1 := bound_dualBlock (fun i => (hv i).le) half hAw hBw
  have hGi' : G₀ ∈ squareIdeal S := by
    change G₀ ∈ squareIdeal ((a : ℂ) • S')
    rw [squareIdeal_smul_eq _ haC]
    exact (squareIdeal S').smul_mem _ hGi.2
  have hG_eq : (b : ℂ) • (G' - c.dualBlock A' B') = G₀ - X := by
    rw [smul_sub, ← dualBlock_smul]
    dsimp only [A', B', X]
    rw [Complex.ofReal_inv, smul_inv_smul₀ hbC, smul_inv_smul₀ hbC]
  have herror : Bound v (G₀ - X) (γ / 2) := by
    apply (hcomp _).mono (fun i => (hv i).le)
    rw [← hG_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, ← mul_assoc]
    have hh := mul_le_mul_of_nonneg_left hGe (show 0 ≤ C₀ * b by positivity)
    calc
      _ ≤ (C₀ * b) * (γ / (2 * C₀ * b)) := hh
      _ = _ := by field_simp
  let k : ℝ := (1 + γ / 2)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : k ≤ 1 := by dsimp [k]; apply inv_le_one_of_one_le₀; linarith
  let G := (k : ℂ) • G₀
  have hG₀ := hXi.add (fun i => (hv i).le) herror
  simp only [add_sub_cancel] at hG₀
  have hbound : Bound v G 1 := by
    have hG := hG₀.smul (k : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk] at hG
    rw [show k * (1 + γ / 2) = 1 from inv_mul_cancel₀ (by positivity)] at hG
    exact hG
  have hdiff : G - X = (k : ℂ) • (G₀ - X) + ((k : ℂ) - 1) • X := by
    dsimp [G]
    module
  refine ⟨G, (squareIdeal S).smul_mem _ hGi', hbound, ?_⟩
  rw [hdiff]
  apply ((herror.smul (k : ℂ)).add (fun i => (hv i).le)
    (hXi.smul ((k : ℂ) - 1))).mono (fun i => (hv i).le)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, abs_of_nonpos (sub_nonpos.mpr hk'), mul_one]
  have heq : k * (1 + γ / 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hle : k * (γ / 2) ≤ γ / 2 := by
    simpa using mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ γ / 2)
  nlinarith

/-- Uniform reach on compact sets with the two specified nonzero endpoint tests.
The separator is scaled into the weighted endpoint unit ball. -/
theorem weighted_reach_on_compact {S : MatrixOp (stepDim d)} (hS : Triangular S)
    (w : Fin (stepDim d) → ℝ) (hw : ∀ i, 0 < w i)
    (K₀ : Set (K (stepDim d) × K (stepDim d))) (hK : IsCompact K₀)
    (hends : ∀ z ∈ K₀, ((standardCopies d).J false).adjoint z.1 ≠ 0 ∧
      ((standardCopies d).J true).adjoint z.2 ≠ 0) :
    ∃ μ > 0, ∀ z ∈ K₀, ∃ A ∈ squareIdeal S,
      Bound w A 1 ∧ μ ≤ (inner ℂ (A z.1) z.2).re := by
  classical
  let c := standardCopies d
  obtain ⟨hc, _, _, hmax⟩ := mixingScore_spec hS
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_opNorm_comparison w hw
  let k : ℝ := (1 + C₀)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hpos (z : K (stepDim d) × K (stepDim d)) (hz : z ∈ K₀) :
      0 < mixingScore S z.1 z.2 := by
    obtain ⟨hm, hp⟩ := hends z hz
    obtain ⟨A, hA, he⟩ := mixing_interpolation hS (v := z.1) (w := z.2) hm
    let a : ℝ := (max 1 ‖A‖)⁻¹
    have ha : 0 < a := by dsimp [a]; positivity
    let A' : MatrixOp (stepDim d) := (a : ℂ) • A
    have hA' : A' ∈ idealBall S := by
      refine ⟨?_, (squareIdeal S).smul_mem _ hA⟩
      rw [show ‖A'‖ = a * ‖A‖ by simp [A', norm_smul, abs_of_pos ha]]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖A‖) ha.le).trans_eq
        (inv_mul_cancel₀ (by positivity : max 1 ‖A‖ ≠ 0))
    apply lt_of_lt_of_le _ ((hmax z.1 z.2).1.2 ⟨⟨A', hA'⟩, rfl⟩)
    have hn := norm_pos_iff.mpr hp
    change 0 < (inner ℂ ((a : ℂ) • A z.1) z.2).re
    rw [inner_smul_left, he, ← (c.J true).adjoint_inner_right]
    simpa [c, inner_self_eq_norm_sq_to_K, Complex.mul_re, ← Complex.ofReal_pow] using
      mul_pos ha (sq_pos_of_pos hn)
  by_cases hne : K₀.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨k * mixingScore S z₀.1 z₀.2, mul_pos hk (hpos z₀ hz₀), ?_⟩
    intro z hz
    obtain ⟨A, hA⟩ := (hmax z.1 z.2).1.1
    refine ⟨(k : ℂ) • A.val, (squareIdeal S).smul_mem _ A.property.2, ?_, ?_⟩
    · apply ((hcomp A.val).smul (k : ℂ)).mono (fun i => (hw i).le)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      calc
        _ ≤ k * (C₀ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A.property.1 hC₀.le) hk.le
        _ ≤ k * (1 + C₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hk.le
        _ = 1 := inv_mul_cancel₀ (by positivity)
    · change k * mixingScore S z₀.1 z₀.2 ≤ (inner ℂ ((k : ℂ) • A.val z.1) z.2).re
      rw [inner_smul_left]
      simpa [Complex.mul_re, hA] using
        mul_le_mul_of_nonneg_left (hmin hz) hk.le
  · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩

end KomorebiLp.WeightedSuccessor
