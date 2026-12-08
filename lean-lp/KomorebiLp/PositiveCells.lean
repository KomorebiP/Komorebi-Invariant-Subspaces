import KomorebiLp.PositiveCompanion.Cells
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! The common affine parametrizations of the cells, with their exact measure scaling. -/

namespace KomorebiLp.PositiveCompanion

open MeasureTheory Set
open scoped ENNReal

noncomputable def Cell.affine (c : Cell) (u : ℝ) : ℝ := c.left + c.length * u

theorem Cell.affine_measurable (c : Cell) : Measurable c.affine := by
  unfold Cell.affine
  fun_prop

theorem Cell.affine_preimage (c : Cell) (hc : 0 < c.length) :
    c.affine ⁻¹' Ico c.left c.right = Ico (0 : ℝ) 1 := by
  ext u
  simp only [mem_preimage, mem_Ico, Cell.affine]
  have hr : c.right = c.left + c.length * 1 := by simp [Cell.length]
  nth_rw 1 [hr]
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hc]
  have hp : c.left ≤ c.left + c.length * u ↔ 0 ≤ u := by
    constructor
    · intro h
      by_contra! hu
      have hm := mul_neg_of_pos_of_neg hc hu
      linarith
    · intro hu
      linarith [mul_nonneg hc.le hu]
  rw [hp]

theorem Cell.map_affine_volume (c : Cell) (hc : 0 < c.length) :
    Measure.map c.affine volume = ENNReal.ofReal c.length⁻¹ • volume := by
  have hadd : Measure.map (fun x : ℝ => c.left + x) volume = volume :=
    map_add_left_eq_self volume c.left
  change Measure.map ((fun x : ℝ => c.left + x) ∘ (fun x : ℝ => c.length * x)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hc.ne',
    abs_of_pos (inv_pos.mpr hc), Measure.map_smul _ (by fun_prop), hadd]

theorem Cell.map_affine_restrict (c : Cell) (hc : 0 < c.length) :
    Measure.map c.affine (volume.restrict (Ico (0 : ℝ) 1)) =
      ENNReal.ofReal c.length⁻¹ • volume.restrict (Ico c.left c.right) := by
  rw [← c.affine_preimage hc, ← Measure.restrict_map c.affine_measurable measurableSet_Ico,
    c.map_affine_volume hc, Measure.restrict_smul]

/-- Affine pullback preserves the cell measure when the parameter interval carries
the cell's total mass. -/
theorem Cell.affine_measurePreserving (c : Cell) (hc : 0 < c.length) :
    MeasurePreserving c.affine
      (ENNReal.ofReal c.length • volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico c.left c.right)) := by
  refine ⟨c.affine_measurable, ?_⟩
  rw [Measure.map_smul _ c.affine_measurable.aemeasurable,
    c.map_affine_restrict hc, smul_smul, ← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]

noncomputable def Cell.pullback (c : Cell) (hc : 0 < c.length)
    (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (volume.restrict (Ico c.left c.right)) →ₗᵢ[𝕜]
      Lp 𝕜 p (ENNReal.ofReal c.length • volume.restrict (Ico (0 : ℝ) 1)) :=
  Lp.compMeasurePreservingₗᵢ 𝕜 c.affine (c.affine_measurePreserving hc)

theorem Cell.half_length (c : Cell) (b : Bool) :
    (c.half b).length = c.length / 2 := by
  cases b <;> simp [Cell.half, Cell.length] <;> ring

theorem Cell.affine_half (c : Cell) (b : Bool) (u : ℝ) :
    (c.half b).affine u = c.affine ((u + if b then 1 else 0) / 2) := by
  cases b <;> simp [Cell.affine, Cell.half, Cell.length] <;> ring

/-- The half-sized measure on each of the two copies matches the matrix estimate. -/
theorem cell_copy_length (n : ℕ) (i : Fin (dim n)) (b : Bool) :
    (cell (n + 1) (slotIndex (dim n) (.inl (i,b)))).length = (cell n i).length / 2 := by
  cases b
  · rw [slot_minus, ((cells_spec n).2.2.2 i).1, Cell.half_length]
  · rw [slot_plus, ((cells_spec n).2.2.2 i).2, Cell.half_length]

noncomputable def Cell.transport (c d : Cell) (x : ℝ) : ℝ :=
  d.affine ((x - c.left) / c.length)

theorem Cell.transport_measurable (c d : Cell) : Measurable (c.transport d) := by
  unfold Cell.transport Cell.affine
  fun_prop

theorem Cell.transport_comp_affine (c d : Cell) (hc : 0 < c.length) :
    c.transport d ∘ c.affine = d.affine := by
  funext u
  have h : (c.affine u - c.left) / c.length = u := by
    unfold Cell.affine
    field_simp [hc.ne']
    ring
  exact congrArg d.affine h

theorem Cell.transport_halves (c d : Cell) (hc : 0 < c.length) (b : Bool) (x : ℝ) :
    (c.half b).transport (d.half b) x = c.transport d x := by
  unfold Cell.transport
  rw [d.affine_half, c.half_length]
  apply congrArg d.affine
  cases b <;> simp only [Cell.half, Bool.false_eq_true, ite_false, ite_true] <;>
    field_simp [hc.ne'] <;> simp only [Cell.length] <;> ring

/-- Exact pushforward for the maps between cells that appear in the ambient action. -/
theorem Cell.map_transport (c d : Cell) (hc : 0 < c.length) (hd : 0 < d.length) :
    Measure.map (c.transport d) (volume.restrict (Ico c.left c.right)) =
      ENNReal.ofReal (c.length / d.length) • volume.restrict (Ico d.left d.right) := by
  rw [← (c.affine_measurePreserving hc).map_eq,
    Measure.map_map (c.transport_measurable d) c.affine_measurable,
    c.transport_comp_affine d hc, Measure.map_smul _ d.affine_measurable.aemeasurable,
    d.map_affine_restrict hd, smul_smul, ← ENNReal.ofReal_mul hc.le, div_eq_mul_inv]

theorem Cell.transport_comp (c d e : Cell) (hd : 0 < d.length) (x : ℝ) :
    d.transport e (c.transport d x) = c.transport e x := by
  exact congrFun (d.transport_comp_affine e hd) ((x - c.left) / c.length)

theorem Cell.transport_mem (c d : Cell) (hc : 0 < c.length) (hd : 0 < d.length)
    {x : ℝ} (hx : x ∈ Ico c.left c.right) : c.transport d x ∈ Ico d.left d.right := by
  change (x - c.left) / c.length ∈ d.affine ⁻¹' Ico d.left d.right
  rw [d.affine_preimage hd]
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hc.le,
    (div_lt_one hc).mpr (sub_lt_sub_right hx.2 _)⟩

theorem Cell.transport_quasiMeasurePreserving (c d : Cell) (hc : 0 < c.length)
    (hd : 0 < d.length) {U : Set ℝ} (hU : Ico d.left d.right ⊆ U) :
    Measure.QuasiMeasurePreserving (c.transport d) (volume.restrict (Ico c.left c.right))
      (volume.restrict U) := by
  refine ⟨c.transport_measurable d, ?_⟩
  rw [c.map_transport d hc hd]
  exact ((Measure.restrict_mono hU le_rfl).absolutelyContinuous).smul_left _

/-- Function-level action of a finite matrix on the cell partition. -/
noncomputable def cellAction {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑ i, (Ico (cells i).left (cells i).right).indicator
    (fun y => ∑ j, A i j * f ((cells i).transport (cells j) y)) x

theorem cellAction_measurable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) {f : ℝ → 𝕜} (hf : Measurable f) :
    Measurable (cellAction cells A f) := by
  classical
  unfold cellAction
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator _ measurableSet_Ico
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul (hf.comp ((cells i).transport_measurable (cells j)))

theorem cellAction_on_cell {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : Matrix ι ι 𝕜) (f : ℝ → 𝕜) {i : ι} {x : ℝ}
    (hx : x ∈ Ico (cells i).left (cells i).right) :
    cellAction cells A f x = ∑ j, A i j * f ((cells i).transport (cells j) x) := by
  classical
  unfold cellAction
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hj
    exact indicator_of_notMem (fun hxj => Set.disjoint_left.mp (disjoint hj) hxj hx) _
  · simp

theorem cellAction_off_cells {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) (f : ℝ → 𝕜) {x : ℝ}
    (hx : ∀ i, x ∉ Ico (cells i).left (cells i).right) :
    cellAction cells A f x = 0 := by
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _

theorem cellAction_congr_ae {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : Matrix ι ι 𝕜) {U : Set ℝ}
    (hU : ∀ i, Ico (cells i).left (cells i).right ⊆ U)
    {f g : ℝ → 𝕜} (hfg : f =ᵐ[volume.restrict U] g) :
    cellAction cells A f =ᵐ[volume.restrict U] cellAction cells A g := by
  have h i j :
      ∀ᵐ x ∂volume, x ∈ Ico (cells i).left (cells i).right →
        f ((cells i).transport (cells j) x) = g ((cells i).transport (cells j) x) := by
    apply (ae_restrict_iff' measurableSet_Ico).mp
    have hq := (cells i).transport_quasiMeasurePreserving (cells j) (hpos i) (hpos j) (hU j)
    exact hq.ae_eq_comp hfg
  have h' := ae_all_iff.mpr (fun i : ι => ae_all_iff.mpr (fun j : ι => h i j))
  filter_upwards [h'.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le] with x hx
  by_cases hx' : ∃ i, x ∈ Ico (cells i).left (cells i).right
  · obtain ⟨i, hi⟩ := hx'
    rw [cellAction_on_cell cells disjoint _ _ hi, cellAction_on_cell cells disjoint _ _ hi]
    exact Finset.sum_congr rfl fun j _ => congrArg (A i j * ·) (hx i j hi)
  · push Not at hx'
    rw [cellAction_off_cells _ _ _ hx', cellAction_off_cells _ _ _ hx']

/-- Multiplicativity holds before passing to equivalence classes or taking a limit. -/
theorem cellAction_mul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A B : Matrix ι ι 𝕜) (f : ℝ → 𝕜) :
    cellAction cells (A * B) f = cellAction cells A (cellAction cells B f) := by
  funext x
  by_cases hx : ∃ i, x ∈ Ico (cells i).left (cells i).right
  · obtain ⟨i, hi⟩ := hx
    rw [cellAction_on_cell cells disjoint _ _ hi, cellAction_on_cell cells disjoint _ _ hi]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [cellAction_on_cell cells disjoint _ _ ((cells i).transport_mem (cells j)
      (hpos i) (hpos j) hi)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(cells i).transport_comp (cells j) (cells k) (hpos j), mul_assoc]
  · push Not at hx
    rw [cellAction_off_cells _ _ _ hx, cellAction_off_cells _ _ _ hx]

theorem cellAction_add {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) (f g : ℝ → 𝕜) :
    cellAction cells A (fun x => f x + g x) =
      fun x => cellAction cells A f x + cellAction cells A g x := by
  funext x
  simp only [cellAction, mul_add, Finset.sum_add_distrib, indicator_add]

theorem cellAction_smul {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) (c : 𝕜) (f : ℝ → 𝕜) :
    cellAction cells A (fun x => c * f x) = fun x => c * cellAction cells A f x := by
  funext x
  unfold cellAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x ∈ Ico (cells i).left (cells i).right
  · rw [indicator_of_mem hi, indicator_of_mem hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · rw [indicator_of_notMem hi, indicator_of_notMem hi, mul_zero]

theorem cellAction_sub_matrix {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A B : Matrix ι ι 𝕜) (f : ℝ → 𝕜) :
    cellAction cells (A - B) f = fun x => cellAction cells A f x - cellAction cells B f x := by
  funext x
  simp only [cellAction, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, indicator_sub]

theorem cellAction_smul_matrix {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (cells : ι → Cell) (A : Matrix ι ι 𝕜) (c : 𝕜) (f : ℝ → 𝕜) :
    cellAction cells (c • A) f = fun x => c * cellAction cells A f x := by
  rw [← cellAction_smul]
  funext x
  simp only [cellAction, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm c]

theorem cell_real_disjoint (n : ℕ) :
    Pairwise fun i j : Fin (dim n) =>
      Disjoint (Ico (cell n i).left (cell n i).right) (Ico (cell n j).left (cell n j).right) := by
  intro i j hij
  apply disjoint_left.2
  intro x hxi hxj
  let u : unitInterval := ⟨x, ((cells_spec n).1 i).1.trans hxi.1,
    hxi.2.le.trans ((cells_spec n).1 i).2.2⟩
  have hui : u ∈ (cell n i).carrier := hxi
  have huj : u ∈ (cell n j).carrier := hxj
  exact disjoint_left.mp ((cells_spec n).2.1 i j hij) hui huj

theorem cell_at_copy (n : ℕ) (i : Fin (dim n)) (b : Bool) :
    cell (n + 1) (slotIndex (dim n) (.inl (i,b))) = (cell n i).half b := by
  cases b
  · rw [slot_minus, ((cells_spec n).2.2.2 i).1]
  · rw [slot_plus, ((cells_spec n).2.2.2 i).2]

end KomorebiLp.PositiveCompanion
