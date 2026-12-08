import KomorebiLp.DyadicTower
import KomorebiLp.TowerSelection

/-! The concrete positive pairings and the half-line invariant-subspace theorem. -/

namespace KomorebiLp.HalfLineResult

open TowerSchedule TowerSplitting TowerObservers DyadicTower DyadicStages DyadicWiring Filter
open scoped ENNReal Topology Polynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] [StepChoice 𝕜 p] (hp : p ≠ ⊤)

theorem pairing : PairingCondition (𝕜 := 𝕜) hp := by
  intro x φ hx hφ
  have hxpos := norm_pos_iff.mpr hx
  have hφpos := norm_pos_iff.mpr hφ
  let a₀ := ‖x‖⁻¹
  let f₀ := ‖φ‖⁻¹
  have ha₀ : 0 < a₀ := inv_pos.mpr hxpos
  have hf₀ : 0 < f₀ := inv_pos.mpr hφpos
  let u := (a₀ : 𝕜) • x
  let ψ := (f₀ : 𝕜) • φ
  let z (n : ℕ) := (a₀ : 𝕜) • approx hp n x
  have hu : ‖u‖ = 1 := by simp [u, a₀, norm_smul, hxpos.ne']
  have hψ : ‖ψ‖ = 1 := by simp [ψ, f₀, norm_smul, hφpos.ne']
  have hz (n : ℕ) : z n ∈ K hp n ∧ ‖z n‖ ≤ 1 := by
    refine ⟨(K hp n).smul_mem _ (approx_mem hp n x).1, ?_⟩
    rw [show z n = (a₀ : 𝕜) • approx hp n x by rfl, norm_smul, RCLike.norm_ofReal, abs_of_pos ha₀]
    exact (mul_le_mul_of_nonneg_left (approx_mem hp n x).2 ha₀.le).trans_eq
      (inv_mul_cancel₀ hxpos.ne')
  have hzlim : Tendsto z atTop (𝓝 u) := (approx_tendsto hp x).const_smul _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzlim (1 / 128) (by norm_num)
  obtain ⟨η, hη, htest⟩ := uniform_right_test (𝕜 := 𝕜) hp
  let η' : ℝ := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'₁ : η' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨j, b, hbj, hb, hpair⟩ :=
    DenseApprox.norming_vector_in_stage (K (𝕜 := 𝕜) hp) (monotone hp) (dense hp) ψ hψ hη' hη'₁
  let n := max N j
  have hnN : N ≤ n := le_max_left _ _
  have hbn : b ∈ K hp n := (monotone hp (le_max_right N j)) hbj
  let β := margin hp n (states (𝕜 := 𝕜) hp n) / 4
  have hβ : 0 < β := div_pos (margin_pos hp n _) (by norm_num)
  refine ⟨β / (f₀ * a₀), div_pos hβ (mul_pos hf₀ ha₀), eventually_atTop.mpr ⟨n + 1, ?_⟩⟩
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let m := n + 1 + k
  let V := Space (𝕜 := 𝕜) hp
  let Q (l : ℕ) := dyadicEquiv (𝕜 := 𝕜) hp l (dim (𝕜 := 𝕜) hp l)
  let a := (Q n).symm ⟨z n, (hz n).1⟩
  let b' := (Q n).symm ⟨b, hbn⟩
  let v := (Q m).symm ⟨z m, (hz m).1⟩
  let D (l : ℕ) := StepSpace.dyadicChart (𝕜 := 𝕜) hp l (dim (𝕜 := 𝕜) hp l)
  let ψ' := ψ.comp (D m).toContinuousLinearMap
  have hcoord (l : ℕ) (y : K hp l) : D l ((Q l).symm y) = y.val :=
    congrArg Subtype.val ((Q l).apply_symm_apply y)
  have hav : D n a = z n := hcoord n _
  have hbv : D n b' = b := hcoord n _
  have hvv : D m v = z m := hcoord m _
  have hvnorm : ‖v‖ ≤ 1 := ((Q m).symm.norm_map _).trans_le (hz m).2
  have hbnorm : ‖b'‖ ≤ 1 := ((Q n).symm.norm_map _).trans_le hb
  have hf : ‖ψ'‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖ψ (D m y)‖ ≤ _
    exact (ψ.le_opNorm _).trans_eq (by rw [(D m).norm_map, hψ])
  have hnear (l : ℕ) (hl : N ≤ l) : ‖z l - u‖ < 1 / 128 := by
    simpa only [dist_eq_norm] using hN l hl
  have hamin : 3 / 4 ≤ ‖a‖ := by
    have htri := norm_sub_norm_le u (z n)
    rw [hu, norm_sub_rev] at htri
    have he : ‖a‖ = ‖z n‖ := ((Q n).symm.norm_map _)
    linarith [hnear n hnN]
  have hnearv : ‖v - BottomObservers.assemble V (up hp) n k (fun _ => a)‖ ≤ 1 / 64 := by
    rw [← (D m).norm_map, map_sub, hvv]
    change ‖z m - StepSpace.dyadicChart hp (n + 1 + k) _ (BottomObservers.assemble V (up hp) n k (fun _ => a))‖ ≤ _
    rw [chart_assemble_constant hp, hav]
    have h := dist_triangle (z m) u (z n)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev u] at h
    have hmN : N ≤ m := hnN.trans (by dsimp [m]; omega)
    linarith [hnear n hnN, hnear m hmN]
  have hbval : 1 - η ≤ RCLike.re (ψ' (BottomObservers.assemble V (up hp) n k (fun _ => b'))) := by
    change 1 - η ≤ RCLike.re (ψ (StepSpace.dyadicChart hp (n + 1 + k) _
      (BottomObservers.assemble V (up hp) n k (fun _ => b'))))
    rw [chart_assemble_constant hp, hbv]
    have he : η' ≤ η := min_le_left _ _
    linarith
  obtain ⟨C, hC, hCpair⟩ := TowerSelection.reach_at_depth hp η htest n k v ψ' a b'
    hvnorm hf hamin hbnorm hnearv hbval
  obtain ⟨q, hq, hbudget⟩ := (budget (𝕜 := 𝕜) hp m).spec C hC.1 hC.2
  let r := Polynomial.X ^ 2 * q
  let A := Polynomial.aeval (stageOperator (𝕜 := 𝕜) hp m) r
  have hA : A = conjugate (Q m) C := by
    change Polynomial.aeval (conjugate (Q m) (block (𝕜 := 𝕜) hp m).op) r = _
    rw [Polynomial.aeval_algHom_apply, hq]
  refine ⟨r, (CoefficientBudget.square_cost q).trans (by gcongr), ?_, ?_⟩
  · rw [show Polynomial.aeval (stageOperator (𝕜 := 𝕜) hp m) r = A by rfl, hA, norm_conjugate]
    exact hC.2
  · let y : K hp m := ⟨approx hp m x, (approx_mem hp m x).1⟩
    have hy : (Q m) v = (a₀ : 𝕜) • y := by
      apply Subtype.ext
      exact hvv
    have he : ψ' (C v) = ((f₀ : 𝕜) * (a₀ : 𝕜)) * φ (A y : HalfLineLp 𝕜 p) := by
      have hCv : (Q m) (C v) = A ((Q m) v) := by rw [hA, conjugate_apply, LinearIsometryEquiv.symm_apply_apply]
      change (f₀ : 𝕜) * φ ((Q m) (C v) : HalfLineLp 𝕜 p) = _
      rw [hCv, hy, map_smul]
      change (f₀ : 𝕜) * φ ((a₀ : 𝕜) • (A y : HalfLineLp 𝕜 p)) = _
      rw [map_smul, smul_eq_mul, mul_assoc]
    rw [he, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul] at hCpair
    exact (div_le_iff₀ (mul_pos hf₀ ha₀)).mpr (by simpa only [mul_comm] using hCpair)

include hp in
/-- Every finite exponent, over the real or complex field, on the half-line. -/
theorem exists_limit_operator :
    ∃ T : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p,
      Tendsto (op hp) atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T := by
  let : Nontrivial (HalfLineLp 𝕜 p) := halfLineLp_nontrivial hp
  obtain ⟨T, hT, ⟨W⟩⟩ := (estimates (𝕜 := 𝕜) hp (pairing hp)).exists_limit_certificate
  exact ⟨T, hT, W.conclusion⟩

include hp in
theorem exists_operator :
    ∃ T : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p,
      ‖T‖ ≤ 1 ∧ spectralRadius 𝕜 T = 0 ∧ Limit.NoInvariant T := by
  obtain ⟨T, _, hT⟩ := exists_limit_operator (𝕜 := 𝕜) hp
  exact ⟨T, hT⟩

end KomorebiLp.HalfLineResult
