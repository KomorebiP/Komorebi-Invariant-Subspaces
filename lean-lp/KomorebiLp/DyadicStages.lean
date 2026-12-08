import KomorebiLp.StepSpace

/-! Concrete stage inclusions in the half-line model. -/

namespace KomorebiLp.DyadicStages

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

noncomputable def indicator (n k : ℕ) (a : 𝕜) : HalfLineLp 𝕜 p :=
  indicatorConstLp p (Dyadic.measurableSet_cell n k)
    ((StepSpace.halfMeasure_cell n k).trans_ne ENNReal.ofReal_ne_top) a

theorem coe_indicator (n k : ℕ) (a : 𝕜) :
    ⇑(indicator n k a : HalfLineLp 𝕜 p) =ᵐ[StepSpace.halfMeasure]
      (Dyadic.cell n k).indicator (fun _ => a) :=
  indicatorConstLp_coeFn

theorem indicator_bisect (n k : ℕ) (a : 𝕜) :
    (indicator n k a : HalfLineLp 𝕜 p) =
      indicator (n + 1) (2 * k) a + indicator (n + 1) (2 * k + 1) a := by
  have hd : Disjoint (Dyadic.cell (n + 1) (2 * k)) (Dyadic.cell (n + 1) (2 * k + 1)) :=
    Dyadic.cells_disjoint _ (by omega)
  have hc := Dyadic.cell_bisect n k
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
    (indicator (p := p) (n + 1) (2 * k) a) (indicator (p := p) (n + 1) (2 * k + 1) a),
    coe_indicator (p := p) n k a, coe_indicator (p := p) (n + 1) (2 * k) a,
    coe_indicator (p := p) (n + 1) (2 * k + 1) a]
    with x h₀ h₁ h₂ h₃
  rw [h₀, Pi.add_apply, h₁, h₂, h₃, hc, Set.indicator_union_of_disjoint hd]

theorem indicator_smul (n k : ℕ) (a : 𝕜) :
    (indicator n k a : HalfLineLp 𝕜 p) = a • indicator n k (1 : 𝕜) := by
  unfold indicator
  rw [StepSpace.smul_indicatorConstLp, mul_one]

noncomputable def stage (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n d : ℕ) :
    Submodule 𝕜 (HalfLineLp 𝕜 p) :=
  Submodule.span 𝕜 (Set.range (fun i : Fin d => (indicator n i (1 : 𝕜) : HalfLineLp 𝕜 p)))

theorem indicator_mem_stage {n d k : ℕ} (hk : k < d) (a : 𝕜) :
    (indicator n k a : HalfLineLp 𝕜 p) ∈ stage 𝕜 p n d := by
  rw [indicator_smul]
  exact (stage 𝕜 p n d).smul_mem _
    (Submodule.subset_span (Set.mem_range_self (⟨k, hk⟩ : Fin d)))

theorem stage_step {d e : ℕ} (h : 2 * d ≤ e) (n : ℕ) :
    stage 𝕜 p n d ≤ stage 𝕜 p (n + 1) e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (indicator n i (1 : 𝕜) : HalfLineLp 𝕜 p) ∈ stage 𝕜 p (n + 1) e
  rw [indicator_bisect]
  have hi := i.isLt
  exact (stage 𝕜 p (n + 1) e).add_mem
    (indicator_mem_stage (by omega) _) (indicator_mem_stage (by omega) _)

theorem stages_monotone (d : ℕ → ℕ) (hd : ∀ n, 2 * d n ≤ d (n + 1)) :
    Monotone (fun n => stage 𝕜 p n (d n)) :=
  monotone_nat_of_le_succ fun n => stage_step (hd n) n

end KomorebiLp.DyadicStages
