import KomorebiLp.BinaryObservers
import KomorebiLp.SlotFibers
import KomorebiLp.TowerSplitting
import KomorebiLp.BottomObservers

/-! Apply the primal reweighting test to the actual finite dyadic slots. -/

namespace KomorebiLp.TowerObservers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open TowerSchedule TowerSplitting DyadicLayout DyadicWiring
open scoped ENNReal Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [BudgetChoice 𝕜 p] [StepChoice 𝕜 p] (hp : p ≠ ⊤)

def slot (N : ℕ) (right : Bool) : Fin (N + 1) := if right then Fin.last N else 0

noncomputable def up (n : ℕ) (right : Bool) : Space (𝕜 := 𝕜) hp n →L[𝕜] Space (𝕜 := 𝕜) hp (n + 1) :=
  let s := step (𝕜 := 𝕜) hp n
  (flatten s.n_pos).toLinearIsometry.toContinuousLinearMap.comp
    (((2 : 𝕜) * scale 𝕜 p n) • FiniteCoupling.insert (slot s.m.N right))

theorem join_eq (n : ℕ) (x y : Space (𝕜 := 𝕜) hp n) :
    BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n x y =
      flatten (step (𝕜 := 𝕜) hp n).n_pos (SlotFibers.join (scale 𝕜 p n) x y) := by
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) (step (𝕜 := 𝕜) hp n).n_pos
  let c := scale 𝕜 p n
  let u : SlotOperators.Slots p (Fin ((step (𝕜 := 𝕜) hp n).m.N + 1)) (Space (𝕜 := 𝕜) hp n) := PiLp.single p 0 x
  let v : SlotOperators.Slots p (Fin ((step (𝕜 := 𝕜) hp n).m.N + 1)) (Space (𝕜 := 𝕜) hp n) :=
    PiLp.single p (Fin.last (step (𝕜 := 𝕜) hp n).m.N) y
  have hc : (((1 / 2 : ℝ) : 𝕜) * ((2 : 𝕜) * c)) = c := by
    push_cast
    field_simp
  change (((1 / 2 : ℝ) : 𝕜) • (up hp n false x + up hp n true y)) = _
  have hx : up hp n false x = P (((2 : 𝕜) * c) • u) := rfl
  have hy : up hp n true y = P (((2 : 𝕜) * c) • v) := rfl
  rw [hx, hy]
  change (((1 / 2 : ℝ) : 𝕜) • (P (((2 : 𝕜) * c) • u) + P (((2 : 𝕜) * c) • v))) = P (c • (u + v))
  rw [← map_add P, ← smul_add, ← map_smul P, smul_smul, hc]

theorem join_pow (n : ℕ) (x y : Space (𝕜 := 𝕜) hp n) :
    ‖BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n x y‖ ^ p.toReal =
      (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) / 2 := by
  rw [join_eq]
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) (step (𝕜 := 𝕜) hp n).n_pos
  change ‖P (SlotFibers.join (scale 𝕜 p n) x y)‖ ^ p.toReal = _
  rw [P.norm_map]
  exact SlotFibers.join_mean_pow hp (step (𝕜 := 𝕜) hp n).n_pos n x y

noncomputable def down (n : ℕ) (right : Bool) : Space (𝕜 := 𝕜) hp (n + 1) →L[𝕜] Space (𝕜 := 𝕜) hp n :=
  let s := step (𝕜 := 𝕜) hp n
  ((scale 𝕜 p n)⁻¹ • (PiLp.proj p (fun _ : Fin (s.m.N + 1) => Space (𝕜 := 𝕜) hp n) (slot s.m.N right))).comp
    (flatten s.n_pos).symm.toLinearIsometry.toContinuousLinearMap

theorem down_pow (n : ℕ) (x : Space (𝕜 := 𝕜) hp (n + 1)) :
    (‖down hp n false x‖ ^ p.toReal + ‖down hp n true x‖ ^ p.toReal) / 2 ≤ ‖x‖ ^ p.toReal := by
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) (step (𝕜 := 𝕜) hp n).n_pos
  have he := SlotFibers.scaled_projections (𝕜 := 𝕜) hp (step (𝕜 := 𝕜) hp n).n_pos n (P.symm x)
  rw [P.symm.norm_map] at he
  exact he

theorem chart_join_duplicate (n : ℕ) (v : Space (𝕜 := 𝕜) hp n) :
    StepSpace.dyadicChart hp (n + 1) (block (𝕜 := 𝕜) hp (n + 1)).d
      (BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n v v) =
      StepSpace.dyadicChart hp n (block (𝕜 := 𝕜) hp n).d v := by
  rw [join_eq]
  have h := include_eq hp n (step (𝕜 := 𝕜) hp n).n_pos v
  rw [slotChart_value, endpointEmbed_apply] at h
  exact h

theorem chart_reassemble_constant (n k : ℕ) (v : Space (𝕜 := 𝕜) hp n) :
    StepSpace.dyadicChart hp (n + k) (block (𝕜 := 𝕜) hp (n + k)).d
      (BinaryObservers.reassemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v)) =
    StepSpace.dyadicChart hp n (block (𝕜 := 𝕜) hp n).d v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (chart_join_duplicate hp (n + k)
      (BinaryObservers.reassemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v))).trans ih

theorem down_join_duplicate (n : ℕ) (right : Bool) (v : Space (𝕜 := 𝕜) hp n) :
    down hp n right (BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n v v) = v := by
  let s := step (𝕜 := 𝕜) hp n
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) s.n_pos
  let c := scale 𝕜 p n
  have hc : c ≠ 0 := by
    have h := SlotFibers.scale_norm_pow (𝕜 := 𝕜) hp n
    change ‖c‖ ^ p.toReal = _ at h
    intro hz
    rw [hz, norm_zero, Real.zero_rpow (p.toReal_pos_iff_ne_top.mpr hp).ne'] at h
    norm_num at h
  rw [join_eq]
  change c⁻¹ • (P.symm (P (SlotFibers.join c v v))) (slot s.m.N right) = v
  rw [P.symm_apply_apply]
  simp only [SlotFibers.join, PiLp.smul_apply, PiLp.add_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hn := first_ne_last s.n_pos
  cases right
  · change (PiLp.single (β := fun _ => Space (𝕜 := 𝕜) hp n) p 0 v) (0 : Fin (s.m.N + 1)) +
      (PiLp.single (β := fun _ => Space (𝕜 := 𝕜) hp n) p (Fin.last s.m.N) v) 0 = v
    rw [PiLp.single_eq_same, PiLp.single_eq_of_ne p hn, add_zero]
  · change (PiLp.single (β := fun _ => Space (𝕜 := 𝕜) hp n) p 0 v) (Fin.last s.m.N) +
      (PiLp.single (β := fun _ => Space (𝕜 := 𝕜) hp n) p (Fin.last s.m.N) v) (Fin.last s.m.N) = v
    rw [PiLp.single_eq_of_ne p hn.symm, PiLp.single_eq_same, zero_add]

theorem project_reassemble_constant (n k : ℕ) (v : Space (𝕜 := 𝕜) hp n) (path : BinaryObservers.Path k) :
    BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k
      (BinaryObservers.reassemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v)) path = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BinaryObservers.project, BinaryObservers.reassemble, down_join_duplicate]
    exact ih _

theorem endpoint_action (n : ℕ) (A B : End (𝕜 := 𝕜) hp n) (x : Space (𝕜 := 𝕜) hp (n + 1)) :
    endpoints hp n A B x = BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n
      (A (down hp n false x)) (B (down hp n true x)) := by
  let s := step (𝕜 := 𝕜) hp n
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) s.n_pos
  let c := scale 𝕜 p n
  have hc : c ≠ 0 := by
    have h := SlotFibers.scale_norm_pow (𝕜 := 𝕜) hp n
    change ‖c‖ ^ p.toReal = _ at h
    intro hz
    rw [hz, norm_zero, Real.zero_rpow (p.toReal_pos_iff_ne_top.mpr hp).ne'] at h
    norm_num at h
  rw [join_eq]
  change P (FiniteSplit.endpoints A B (P.symm x)) = P
    (SlotFibers.join c (A (c⁻¹ • (P.symm x) 0)) (B (c⁻¹ • (P.symm x) (Fin.last s.m.N))))
  congr 1
  apply PiLp.ext
  intro i
  simp only [FiniteSplit.endpoints, SlotOperators.diag_apply, SlotFibers.join, PiLp.smul_apply, PiLp.add_apply]
  have hn := first_ne_last s.n_pos
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, PiLp.single_eq_same, PiLp.single_eq_of_ne p hn, add_zero,
      map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · by_cases hlast : i = Fin.last s.m.N
    · subst i
      simp only [hn.symm, ite_false, ite_true, PiLp.single_eq_same, PiLp.single_eq_of_ne p hn.symm,
        zero_add, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · simp only [hi, hlast, ite_false, PiLp.single_eq_of_ne p hi, PiLp.single_eq_of_ne p hlast,
        zero_add, smul_zero, zero_apply]

include hp in
theorem p_toReal_ge_one : 1 ≤ p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr Fact.out

theorem primal_first_moment (n k : ℕ) (x : Space (𝕜 := 𝕜) hp (n + k)) :
    BinaryObservers.avg k (fun s => ‖BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k x s‖) ≤ ‖x‖ :=
  BinaryObservers.avg_project_norm (Space (𝕜 := 𝕜) hp) (down hp) p.toReal (p_toReal_ge_one hp) (down_pow hp) n k x

theorem dual_first_moment (n k : ℕ) (φ : Space (𝕜 := 𝕜) hp (n + k) →L[𝕜] 𝕜) :
    BinaryObservers.avg k (fun s => ‖BinaryObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ s‖) ≤ ‖φ‖ :=
  BinaryObservers.avg_restrict_norm (Space (𝕜 := 𝕜) hp) (up hp) p.toReal (p_toReal_ge_one hp) (join_pow hp) n k φ

theorem uniform_dual_test :
    ∃ η > (0 : ℝ), ∀ (n k : ℕ) (φ : Space (𝕜 := 𝕜) hp (n + k) →L[𝕜] 𝕜)
      (v : Space (𝕜 := 𝕜) hp n), ‖φ‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η ≤ RCLike.re (φ (BinaryObservers.reassemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v))) →
      Fibers.mass (BinaryObservers.weight k) (fun s =>
        RCLike.re (BinaryObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ s v) ≤ 1 / 2) ≤ 1 / 16 := by
  exact BinaryObservers.dual_bad_mass (Space (𝕜 := 𝕜) hp) (up hp) p.toReal (p_toReal_ge_one hp) (join_pow hp)

theorem uniform_right_test :
    ∃ η > (0 : ℝ), ∀ n k (φ : Space (𝕜 := 𝕜) hp (n + 1 + k) →L[𝕜] 𝕜)
      (v : Space (𝕜 := 𝕜) hp n), ‖φ‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η ≤ RCLike.re (φ (BottomObservers.assemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v))) →
      Fibers.mass (BinaryObservers.weight k) (fun path =>
        RCLike.re (BottomObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ (path, true) v) ≤ 1 / 2) ≤ 1 / 8 :=
  BottomObservers.bad_mass_right (Space (𝕜 := 𝕜) hp) (up hp) p.toReal (p_toReal_ge_one hp) (join_pow hp)

theorem chart_assemble_constant (n k : ℕ) (v : Space (𝕜 := 𝕜) hp n) :
    StepSpace.dyadicChart hp (n + 1 + k) (block (𝕜 := 𝕜) hp (n + 1 + k)).d
      (BottomObservers.assemble (Space (𝕜 := 𝕜) hp) (up hp) n k (fun _ => v)) =
    StepSpace.dyadicChart hp n (block (𝕜 := 𝕜) hp n).d v :=
  (chart_reassemble_constant hp (n + 1) k (BinaryObservers.join (Space (𝕜 := 𝕜) hp) (up hp) n v v)).trans
    (chart_join_duplicate hp n v)

theorem down_norm_bound (n : ℕ) (right : Bool) (x : Space (𝕜 := 𝕜) hp (n + 1)) :
    ‖down hp n right x‖ ≤ 2 * ‖x‖ := by
  let s := step (𝕜 := 𝕜) hp n
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) s.n_pos
  let c := scale 𝕜 p n
  have hc : 1 / 2 ≤ ‖c‖ := (SlotFibers.scale_bounds (𝕜 := 𝕜) hp n).1
  have hi : ‖c‖⁻¹ ≤ 2 := by
    have h := inv_le_inv₀ (by linarith : 0 < ‖c‖) (by norm_num : 0 < (1 / 2 : ℝ))
    simpa only [inv_div, div_one] using h.mpr hc
  change ‖c⁻¹ • (P.symm x) (slot s.m.N right)‖ ≤ _
  rw [norm_smul, norm_inv]
  exact mul_le_mul hi ((PiLp.norm_apply_le (P.symm x) _).trans_eq (P.symm.norm_map x)) (norm_nonneg _) (by norm_num)

theorem leaf_reach (n : ℕ) (v : Space (𝕜 := 𝕜) hp (n + 1))
    (φ : Space (𝕜 := 𝕜) hp (n + 1) →L[𝕜] 𝕜) (b : Space (𝕜 := 𝕜) hp n)
    (hv : ‖v‖ ≤ 8) (hφ : ‖φ‖ ≤ 8) (hb : ‖b‖ ≤ 1)
    (hl : 1 / 2 ≤ ‖down hp n false v‖) (hr : 1 / 2 ≤ RCLike.re (φ (up hp n true b))) :
    ∃ A : End (𝕜 := 𝕜) hp (n + 1), Admissible hp (n + 1) A ∧
      margin hp n (states (𝕜 := 𝕜) hp n) ≤ RCLike.re (φ (A v)) := by
  let s := step (𝕜 := 𝕜) hp n
  let P := flatten (𝕜 := 𝕜) (p := p) (d := (block (𝕜 := 𝕜) hp n).d) s.n_pos
  let c := scale 𝕜 p n
  let x := P.symm v
  let ψ := φ.comp P.toLinearIsometry.toContinuousLinearMap
  have hx : ‖x‖ ≤ 8 := (P.symm.norm_map v).trans_le hv
  have hψ : ‖ψ‖ ≤ 8 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    change ‖φ (P w)‖ ≤ _
    exact (φ.le_opNorm _).trans (by rw [P.norm_map]; gcongr)
  have hscale := SlotFibers.scale_bounds (𝕜 := 𝕜) hp n
  have hc : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) hscale.1
  have hleft : 1 / 4 ≤ ‖x 0‖ := by
    change 1 / 2 ≤ ‖c⁻¹ • x 0‖ at hl
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, le_div_iff₀ hc] at hl
    have h := mul_le_mul_of_nonneg_left hscale.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  let f := ψ.comp (FiniteCoupling.insert (Fin.last s.m.N))
  have hright : 1 / 4 ≤ ‖f‖ := by
    have he : φ (up hp n true b) = ((2 : 𝕜) * c) * f b := by
      change ψ (((2 : 𝕜) * c) • FiniteCoupling.insert (Fin.last s.m.N) b) = _
      rw [map_smul, smul_eq_mul]
      rfl
    have hle : RCLike.re (φ (up hp n true b)) ≤ 2 * ‖f‖ := calc
      _ ≤ ‖φ (up hp n true b)‖ := RCLike.re_le_norm _
      _ = ‖(2 : 𝕜)‖ * ‖c‖ * ‖f b‖ := by rw [he, norm_mul, norm_mul]
      _ ≤ 2 * ‖f‖ := by
        rw [RCLike.norm_two]
        apply mul_le_mul ((mul_le_mul_of_nonneg_left hscale.2 (by norm_num)).trans_eq (mul_one _))
          ((f.le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)) (norm_nonneg _) (by norm_num)
    linarith
  obtain ⟨q, hq, hpair⟩ :=
    (StepChoice.select hp n (states (𝕜 := 𝕜) hp n)).2.spec x ψ hx hψ hleft hright
  let A := conjugate P (Polynomial.aeval s.op (Polynomial.X ^ 2 * q))
  have hA : A = Polynomial.aeval (block (𝕜 := 𝕜) hp (n + 1)).op (Polynomial.X ^ 2 * q) :=
    (Polynomial.aeval_algHom_apply (conjugate P) s.op (Polynomial.X ^ 2 * q)).symm
  refine ⟨A, ⟨⟨q, (CoefficientBudget.squareEval_apply _ _).trans hA.symm⟩, ?_⟩, ?_⟩
  · exact (norm_conjugate _ _).trans_le hq
  · exact hpair

/-- A margin on half the paths survives the endpoint assembly and its split error. -/
theorem lift_good_pairings (n k : ℕ) (x : Space (𝕜 := 𝕜) hp (n + k))
    (φ : Space (𝕜 := 𝕜) hp (n + k) →L[𝕜] 𝕜) (hx : ‖x‖ ≤ 1) (hφ : ‖φ‖ ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hfloor : (states (𝕜 := 𝕜) hp n).floor ≤ μ)
    (good : BinaryObservers.Path k → Prop) (hm : 1 / 2 ≤ Fibers.mass (BinaryObservers.weight k) good)
    (hgood : ∀ path, good path → ∃ A : End (𝕜 := 𝕜) hp n, Admissible hp n A ∧
      μ ≤ RCLike.re (BinaryObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ path
        (A (BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k x path)))) :
    ∃ C : End (𝕜 := 𝕜) hp (n + k), Admissible hp (n + k) C ∧ μ / 4 ≤ RCLike.re (φ (C x)) := by
  classical
  have hg (path : BinaryObservers.Path k) : ∃ A : End (𝕜 := 𝕜) hp n, Admissible hp n A ∧
      (if good path then μ else 0) ≤ RCLike.re (BinaryObservers.restrict (Space (𝕜 := 𝕜) hp) (up hp) n k φ path
        (A (BinaryObservers.project (Space (𝕜 := 𝕜) hp) (down hp) n k x path))) := by
    by_cases h : good path
    · simpa only [h, ite_true] using hgood path h
    · refine ⟨0, admissible_zero hp n, ?_⟩
      simp [h]
  choose A hA hpairs using hg
  let leaves := BinaryObservers.leafTree (Space (𝕜 := 𝕜) hp) n k A
  let D := Propagation.assemble (endpoints hp) n k leaves
  have hD : μ / 2 ≤ RCLike.re (φ (D x)) := by
    change μ / 2 ≤ RCLike.re (φ (Propagation.assemble (endpoints hp) n k
      (BinaryObservers.leafTree (Space (𝕜 := 𝕜) hp) n k A) x))
    rw [BinaryObservers.assemble_pairing (Space (𝕜 := 𝕜) hp) (up hp) (down hp) _ (endpoint_action hp)]
    exact Fibers.mean_pairing_ge _ _ good μ (fun s => (BinaryObservers.weight_pos k s).le) hμ.le hm
      (fun s h => by simpa only [h, ite_true] using hpairs s)
      (fun s h => by simpa only [h, ite_false] using hpairs s)
  obtain ⟨C, hC, hgap⟩ := TowerSplitting.split_tree hp n k leaves
    (BinaryObservers.leafTree_admissible (Space (𝕜 := 𝕜) hp) (Admissible hp) n k A hA)
  have hdiff : RCLike.re (φ (D x)) - RCLike.re (φ (C x)) ≤ (states (𝕜 := 𝕜) hp n).floor / 8 := by
    rw [← map_sub, ← map_sub, ← sub_apply]
    apply (RCLike.re_le_norm _).trans
    apply (φ.le_opNorm _).trans
    calc
      _ ≤ ‖(D - C) x‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
      _ ≤ ‖D - C‖ * ‖x‖ := (D - C).le_opNorm x
      _ ≤ ‖D - C‖ := mul_le_of_le_one_right (norm_nonneg _) hx
      _ = ‖C - D‖ := norm_sub_rev _ _
      _ ≤ _ := hgap
  exact ⟨C, hC, by linarith⟩

end KomorebiLp.TowerObservers
