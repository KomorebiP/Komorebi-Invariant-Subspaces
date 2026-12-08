import KomorebiLp.CommonSuccessor
import KomorebiLp.CommonReach
import KomorebiLp.TowerSchedule

/-! Uniform Reach margins for the sewn real successor in both scalar fields. -/

namespace KomorebiLp.CommonStageReach

open CommonMatrix CommonSlots CommonSuccessor DyadicLayout DyadicWiring
open scoped ENNReal Polynomial
open Polynomial

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {τ : ℝ} {b : Block d}

noncomputable def left (s : Step b τ) := slotMask (d := d) s.order.count_pos 0
noncomputable def right (s : Step b τ) := slotMask (d := d) s.order.count_pos (Fin.last s.order.count)

section Field

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (s : Step b τ) (hp : p ≠ ⊤) (hd : 0 < d) (hτ : 0 < τ)
variable (hn : UniformBound b.op 1) (hnext : UniformBound s.next.op 1)

include hp hd hτ hn hnext in
theorem mask_annihilation :
    (∀ v : Space 𝕜 p (Fin (d * (s.order.count + 1))),
      realAction (left s) ((realAction s.next.op ^ (d * d)) v) = 0) ∧
    (∀ v : Space 𝕜 p (Fin (d * (s.order.count + 1))),
      (realAction s.next.op ^ (d * d)) (realAction (right s) v) = 0) := by
  let S := s.realizeStep (𝕜 := 𝕜) (p := p) hp hd hτ hn hnext
  let F := flatten (𝕜 := 𝕜) (p := p) (d := d) s.order.count_pos
  have hU : realAction (p := p) s.next.op = conjugate F S.op := by
    change _ = conjugate F (conjugate F.symm (realAction s.next.op))
    ext x
    simp
  have h := FiniteCoupling.endpoint_annihilation _ (realize b hd).nilpotent S.m S.op S.ε S.seam
  constructor <;> intro v
  · rw [left, mask_action, hU, ← map_pow, conjugate_apply, conjugate_apply,
      LinearIsometryEquiv.symm_apply_apply]
    change F (FiniteCoupling.insert 0 ((S.op ^ (d * d)) (F.symm v) 0)) = 0
    have hzero : (S.op ^ (d * d)) (F.symm v) 0 = 0 := h.1 (F.symm v)
    rw [hzero, map_zero, map_zero]
  · rw [right, mask_action, hU, ← map_pow, conjugate_apply, conjugate_apply,
      LinearIsometryEquiv.symm_apply_apply]
    change F ((S.op ^ (d * d)) (PiLp.single p (Fin.last s.order.count) (F.symm v (Fin.last s.order.count)))) = 0
    have hzero : (S.op ^ (d * d))
        (PiLp.single p (Fin.last s.order.count) (F.symm v (Fin.last s.order.count))) = 0 :=
      h.2 (F.symm v (Fin.last s.order.count))
    rw [hzero, map_zero]

include hp hd hτ hn hnext in
theorem reference_margin (B η : ℝ) (hη : 0 < η) :
    ∃ μ > (0 : ℝ), CommonReach.Margin 𝕜 p s.next.op (left s) (right s) B η μ := by
  let U := realAction (𝕜 := 𝕜) (p := p) s.next.op
  have hnil : U ^ (d * (s.order.count + 1)) = 0 := by
    dsimp [U]
    rw [← map_pow, s.next.nilpotent, map_zero]
  let m := s.realizeMultiplier (𝕜 := 𝕜) hp hd hτ hn
  have hk : 2 * (d * d) + 1 ≤ d * (s.order.count + 1) := by
    have h := Nat.mul_le_mul_right d m.enough
    change 2 * d * d ≤ s.order.count * d at h
    rw [Nat.mul_add, mul_comm d s.order.count, mul_one]
    nlinarith
  have h := mask_annihilation (𝕜 := 𝕜) s hp hd hτ hn hnext
  exact UniformReach.endpoint_margin U hnil hk (CommonCyclic.seed p s.next.seed)
    (CommonCyclic.basis s.next.op s.next.seed s.next.cyclic)
    (CommonCyclic.basis_cyclic s.next.op s.next.seed s.next.cyclic)
    (realAction (left s)) (realAction (right s)) h.1 h.2 B η hη

noncomputable def realizedReach (μ : ℝ) (hμ : 0 < μ)
    (hMargin : CommonReach.Margin 𝕜 p s.next.op (left s) (right s) 8 (1 / 4) μ) :
    TowerSchedule.Reach (realize b hd) (s.realizeStep (𝕜 := 𝕜) (p := p) hp hd hτ hn hnext) := by
  let S := s.realizeStep (𝕜 := 𝕜) (p := p) hp hd hτ hn hnext
  let F := flatten (𝕜 := 𝕜) (p := p) (d := d) s.order.count_pos
  let U := realAction (𝕜 := 𝕜) (p := p) s.next.op
  have hU : conjugate F S.op = U := by
    change conjugate F (conjugate F.symm U) = U
    ext x
    simp
  refine ⟨μ, hμ, ?_⟩
  intro v φ hv hφ hl hr
  let V := SlotOperators.Slots p (Fin (s.order.count + 1)) (Coordinates 𝕜 p d)
  change V at v
  change V →L[𝕜] 𝕜 at φ
  change ‖v‖ ≤ 8 at hv
  change ‖φ‖ ≤ 8 at hφ
  change 1 / 4 ≤ ‖v 0‖ at hl
  let ψ := φ.comp F.symm.toLinearIsometry.toContinuousLinearMap
  have hv' : ‖F v‖ ≤ 8 := (F.norm_map v).trans_le hv
  have hψ : ‖ψ‖ ≤ 8 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖φ (F.symm x)‖ ≤ _
    exact (φ.le_opNorm _).trans (by rw [F.symm.norm_map]; gcongr)
  have hl' : 1 / 4 ≤ ‖realAction (left s) (F v)‖ := by
    rw [left, mask_action, conjugate_apply]
    change 1 / 4 ≤ ‖F (PiLp.single p 0 (F.symm (F v) 0))‖
    rw [F.symm_apply_apply, F.norm_map]
    change 1 / 4 ≤ ‖PiLp.single (β := fun _ : Fin (s.order.count + 1) => Coordinates 𝕜 p d) p 0 (v 0)‖
    rwa [PiLp.norm_single]
  let I := FiniteCoupling.insert (𝕜 := 𝕜) (p := p) (E := Coordinates 𝕜 p d) (Fin.last s.order.count)
  let J := F.toLinearIsometry.toContinuousLinearMap.comp I
  let H := ψ.comp (realAction (right s))
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖F (PiLp.single p (Fin.last s.order.count) w)‖ ≤ 1 * ‖w‖
    rw [F.norm_map, PiLp.norm_single, one_mul]
  have he : H.comp J = φ.comp I := by
    ext w
    change φ (F.symm (realAction (right s) (F (I w)))) = φ (I w)
    rw [right, mask_action, conjugate_apply, F.symm_apply_apply, F.symm_apply_apply]
    change φ (I ((I w) (Fin.last s.order.count))) = φ (I w)
    have hi : I w (Fin.last s.order.count) = w := PiLp.single_eq_same p _ _
    rw [hi]
  change 1 / 4 ≤ ‖φ.comp I‖ at hr
  have hr' : 1 / 4 ≤ ‖H‖ := hr.trans (he ▸ (ContinuousLinearMap.opNorm_comp_le H J).trans
    (mul_le_of_le_one_right (norm_nonneg _) hJ))
  obtain ⟨a, ha, hpair⟩ := hMargin (F v) ψ hv' hψ hl' hr'
  let A : V →L[𝕜] V := Polynomial.aeval S.op (X ^ 2 * a)
  have hA : conjugate F A = Polynomial.aeval U (X ^ 2 * a) := by
    rw [← hU]
    exact (Polynomial.aeval_algHom_apply (conjugate F) S.op (X ^ 2 * a)).symm
  refine ⟨a, ?_, ?_⟩
  · change ‖A‖ ≤ 1
    rw [← norm_conjugate F A, hA]
    exact ha
  · rw [← hA] at hpair
    change μ ≤ RCLike.re (φ (F.symm (F (A (F.symm (F v)))))) at hpair
    rw [F.symm_apply_apply, F.symm_apply_apply] at hpair
    exact hpair

end Field

theorem uniform_margin (s : Step b τ) (hd : 0 < d) (hτ : 0 < τ)
    (hn : UniformBound b.op 1) (hnext : UniformBound s.next.op 1) :
    ∃ μ > (0 : ℝ),
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], CommonReach.Margin ℝ p s.next.op (left s) (right s) 8 (1 / 4) μ) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], CommonReach.Margin ℂ p s.next.op (left s) (right s) 8 (1 / 4) μ) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let D : ℝ := max 1 (Fintype.card (Fin (d * (s.order.count + 1))) : ℝ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  -- The reference proof is real or complex. Obtain the minimum of their margins.
  obtain ⟨mR, hR, r⟩ := reference_margin (𝕜 := ℝ) s ENNReal.one_ne_top hd hτ hn hnext
    (D * 8) (1 / 4 / D) (by positivity)
  obtain ⟨mC, hC, c⟩ := reference_margin (𝕜 := ℂ) s ENNReal.one_ne_top hd hτ hn hnext
    (D * 8) (1 / 4 / D) (by positivity)
  refine ⟨min mR mC / D ^ 2, div_pos (lt_min hR hC) (by positivity), ?_, ?_⟩
  · intro p instp v φ hv hf hl hh
    have hr := CommonReach.transfer (𝕜 := ℝ) s.next.op (left s) (right s) 8 (1 / 4) mR
      (by norm_num) r p
    obtain ⟨a, ha, hpair⟩ := hr v φ hv hf hl hh
    exact ⟨a, ha, ((div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans hpair)⟩
  · intro p instp v φ hv hf hl hh
    have hc := CommonReach.transfer (𝕜 := ℂ) s.next.op (left s) (right s) 8 (1 / 4) mC
      (by norm_num) c p
    obtain ⟨a, ha, hpair⟩ := hc v φ hv hf hl hh
    exact ⟨a, ha, ((div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hpair)⟩

end KomorebiLp.CommonStageReach
