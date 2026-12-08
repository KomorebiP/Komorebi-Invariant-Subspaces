import KomorebiLp.CommonTower
import KomorebiLp.JointDensity

/-! Read the shared matrix on the dense common dyadic core and pass to the limit. -/

namespace KomorebiLp.CommonLimits

open Filter MeasureTheory CommonTower DyadicMatrixValues CommonMatrix DyadicStages
open scoped ENNReal Topology BigOperators

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable (view : FieldView 𝕜)

noncomputable def operator (hp : p ≠ ⊤) : HalfLineLp 𝕜 p →L[𝕜] HalfLineLp 𝕜 p := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  let : TowerSchedule.StepChoice 𝕜 p := stepChoice view
  exact Classical.choose (exists_shared_limit (p := p) view hp).2

theorem operator_spec (hp : p ≠ ⊤) :
    letI := budgetChoice (p := p) view
    letI := stepChoice (p := p) view
    Tendsto (DyadicTower.op hp) atTop (𝓝 (operator view hp)) ∧
      ‖operator view hp‖ ≤ 1 ∧ spectralRadius 𝕜 (operator view hp) = 0 ∧ Limit.NoInvariant (operator view hp) :=
  Classical.choose_spec (exists_shared_limit (p := p) view hp).2

theorem op_render (hp : p ≠ ⊤) (n : ℕ) (x : Fin (CommonSchedule.states n).d → 𝕜) :
    letI := budgetChoice (p := p) view
    letI := stepChoice (p := p) view
    DyadicTower.op hp n (render n (CommonSchedule.states n).d x) =
      render n (CommonSchedule.states n).d (fun i => ∑ j, ((CommonSchedule.states n).block.op i j : 𝕜) * x j) := by
  let : TowerSchedule.BudgetChoice 𝕜 p := budgetChoice view
  let : TowerSchedule.StepChoice 𝕜 p := stepChoice view
  let P (s : TowerSchedule.State 𝕜 p) : Prop :=
    ∀ z : Fin s.block.d → 𝕜, DyadicTower.op hp n (render n s.block.d z) =
      render n s.block.d (WithLp.ofLp (s.block.op (WithLp.toLp p z)))
  have h : P (TowerSchedule.states hp n) := by
    intro z
    let d := DyadicTower.dim (𝕜 := 𝕜) hp n
    let Q := dyadicEquiv (𝕜 := 𝕜) hp n d
    let V := chartInput p n d z
    have hv : render n d z = (Q V : HalfLineLp 𝕜 p) := (chartInput_value hp n d z).symm
    change DyadicTower.op hp n (render n d z) =
      render n d (WithLp.ofLp ((TowerSchedule.block hp n).op (WithLp.toLp p z)))
    rw [hv, DyadicTower.op, DyadicTower.representation_value]
    change (Q ((TowerSchedule.block hp n).op (Q.symm (Q V))) : HalfLineLp 𝕜 p) = _
    rw [Q.symm_apply_apply]
    have ha : (TowerSchedule.block hp n).op V =
        chartInput p n d (WithLp.ofLp ((TowerSchedule.block hp n).op (WithLp.toLp p z))) := by
      change (TowerSchedule.block hp n).op ((normalization p n : 𝕜)⁻¹ • WithLp.toLp p z) =
        (normalization p n : 𝕜)⁻¹ • _
      exact map_smul _ _ _
    rw [ha]
    exact chartInput_value hp n d _
  have he : P (stage hp (CommonSchedule.states n)) := stages_eq view hp n ▸ h
  have hx := he x
  rw [show WithLp.ofLp ((stage hp (CommonSchedule.states n)).block.op (WithLp.toLp p x)) =
    (fun i => ∑ j, ((CommonSchedule.states n).block.op i j : 𝕜) * x j) from
    funext (realAction_apply _ _)] at hx
  exact hx

noncomputable abbrev dimension (n : ℕ) := (CommonSchedule.states n).d

theorem coverage (R : ℕ) : ∀ᶠ n in atTop, R * 2 ^ n ≤ dimension n := by
  apply DyadicDense.coverage_of_growth dimension (CommonSchedule.states 0).d_pos
  intro n
  let a := CommonSchedule.states n
  let s := CommonSchedule.step n a
  have hd := a.d_pos
  have hEnough := s.order.enough
  have he := s.order.count_succ
  have hSize := OrderedBlocks.withEndpoints_size s.order.mid
  change 3 * a.d ≤ a.d * (s.order.count + 1)
  rw [Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ (by omega)

theorem agrees (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (x : HalfLineLp 𝕜 p) (y : HalfLineLp 𝕜 q) (hxy : x =ᵐ[StepSpace.halfMeasure] y) :
    operator view hp x =ᵐ[StepSpace.halfMeasure] operator view hq y := by
  have hx (k : ℕ) := JointDensity.joint_render hp hq dimension coverage x y hxy k (ε := TowerSchedule.rate k)
    (TowerSchedule.rate_pos k)
  choose n hn z hpclose hqclose using hx
  have hlimn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hu : Tendsto (fun k => render (p := p) (n k) (dimension (n k)) (z k)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hpclose k).le) TowerSchedule.rate_tendsto
  have hv : Tendsto (fun k => render (p := q) (n k) (dimension (n k)) (z k)) atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hqclose k).le) TowerSchedule.rate_tendsto
  have ha (k : ℕ) := op_render (p := p) view hp (n k) (z k)
  have hb (k : ℕ) := op_render (p := q) view hq (n k) (z k)
  refine CompatibleLimits.operator_limit_ae_eq _ _ _ _
    ((operator_spec view hp).1.comp hlimn) ((operator_spec view hq).1.comp hlimn) _ _ _ _ hu hv ?_
  intro k
  simp only [Function.comp_apply]
  rw [ha k, hb k]
  exact render_compat _ _ _

noncomputable def ofRealLp : HalfLineLp ℝ p →L[ℝ] HalfLineLp ℂ p :=
  Complex.ofRealCLM.compLpL p StepSpace.halfMeasure

theorem ofRealLp_ae (x : HalfLineLp ℝ p) :
    ofRealLp x =ᵐ[StepSpace.halfMeasure] fun t => (x t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL x

theorem ofReal_render (n d : ℕ) (x : Fin d → ℝ) :
    ofRealLp (render (p := p) n d x) = render n d (fun i => (x i : ℂ)) :=
  Lp.ext ((ofRealLp_ae _).trans (render_real_complex n d x))

theorem restricts_real (hp : p ≠ ⊤) (x : HalfLineLp ℝ p) :
    operator complexView hp (ofRealLp x) = ofRealLp (operator realView hp x) := by
  have hx (k : ℕ) := JointDensity.joint_render hp hp dimension coverage x x
    (Filter.EventuallyEq.rfl) k (ε := TowerSchedule.rate k) (TowerSchedule.rate_pos k)
  choose n hn z hpclose hqclose using hx
  have hlimn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let u (k : ℕ) := render (p := p) (n k) (dimension (n k)) (z k)
  have hu : Tendsto u atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hpclose k).le) TowerSchedule.rate_tendsto
  have hv : Tendsto (fun k => ofRealLp (u k)) atTop (𝓝 (ofRealLp x)) :=
    (ofRealLp.continuous.tendsto x).comp hu
  have hreal := ((operator_spec realView hp).1.comp hlimn).prodMk_nhds hu
  have hcomplex := ((operator_spec complexView hp).1.comp hlimn).prodMk_nhds hv
  have h := CompatibleLimits.real_complex_limit_ae_eq _ _ _ _
    ((isBoundedBilinearMap_apply.continuous.tendsto _).comp hreal)
    ((isBoundedBilinearMap_apply.continuous.tendsto _).comp hcomplex) ?_
  · exact Lp.ext (h.symm.trans (ofRealLp_ae _).symm)
  · intro k
    dsimp only [u, Function.comp_apply]
    rw [ofReal_render, op_render, op_render]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    let v (i : Fin (dimension (n k))) : ℝ := ∑ j, (CommonSchedule.states (n k)).block.op i j * z k j
    have h := render_real_complex (p := p) (q := p) (n k) (dimension (n k)) v
    have hcast : (fun i => (v i : ℂ)) =
        fun i => ∑ j, ((CommonSchedule.states (n k)).block.op i j : ℂ) * (z k j : ℂ) := by
      funext i
      unfold v
      push_cast
      rfl
    rw [hcast] at h
    exact h

end KomorebiLp.CommonLimits
