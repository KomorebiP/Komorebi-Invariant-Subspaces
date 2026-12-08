import KomorebiLp.AtomicFinite
import KomorebiOrderTwoInterpolation

/-! Apply order-two interpolation to the last-slot targets of the signed grid. -/

open Polynomial
open scoped ENNReal NNReal Topology

namespace KomorebiAtomic

open KomorebiLp.AtomicFinite KomorebiLp.SlotOperators KomorebiLp.AtomicLinearSplit

/-- A bounded Lipschitz operator field can be evaluated on the diagonal
after a bounded-support cutoff. The estimate is uniform in the dimension. -/
theorem cutoff_evaluation_lipschitz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : V → (V →L[ℂ] V)) (ψ : V → ℝ) {B L K R : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hP : ∀ x, ‖P x‖ ≤ B) (hLip : ∀ x y, ‖P x - P y‖ ≤ L * ‖x - y‖)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    (hψLip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hψSupp : ∀ x, R ≤ ‖x‖ → ψ x = 0) :
    ∀ x y, ‖(ψ x : ℂ) • P x x - (ψ y : ℂ) • P y y‖ ≤
      (B + L * R + K * B * R) * ‖x - y‖ := by
  intro x y
  wlog hxy : ‖y‖ ≤ ‖x‖ generalizing x y with h
  · simpa only [norm_sub_rev] using h y x (le_of_not_ge hxy)
  by_cases hy : R ≤ ‖y‖
  · simp [hψSupp x (hy.trans hxy), hψSupp y hy]
    positivity
  have hyr : ‖y‖ ≤ R := (lt_of_not_ge hy).le
  have he :
      (ψ x : ℂ) • P x x - (ψ y : ℂ) • P y y =
        (ψ x : ℂ) • P x (x - y) + (ψ x : ℂ) • (P x - P y) y +
          ((ψ x - ψ y : ℝ) : ℂ) • P y y := by
    push_cast
    simp only [Pi.sub_apply, map_sub, smul_sub, sub_smul]
    abel
  have hscalar (x : V) : ‖(ψ x : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ₀ x)] using hψ₁ x
  have h₁ : ‖(ψ x : ℂ) • P x (x - y)‖ ≤ B * ‖x - y‖ := by
    rw [norm_smul]
    calc
      _ ≤ 1 * (B * ‖x - y‖) := mul_le_mul (hscalar x)
        (((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hP x) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h₂ : ‖(ψ x : ℂ) • (P x - P y) y‖ ≤ (L * ‖x - y‖) * R := by
    rw [norm_smul]
    calc
      _ ≤ 1 * ((L * ‖x - y‖) * R) := mul_le_mul (hscalar x)
        (((P x - P y).le_opNorm _).trans (mul_le_mul (hLip x y) hyr
          (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h₃ : ‖((ψ x - ψ y : ℝ) : ℂ) • P y y‖ ≤ (K * ‖x - y‖) * (B * R) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hψLip x y)
      (((P y).le_opNorm _).trans (mul_le_mul (hP y) hyr (norm_nonneg _) hB))
      (norm_nonneg _) (by positivity)
  rw [he]
  calc
    _ ≤ ‖(ψ x : ℂ) • P x (x - y)‖ + ‖(ψ x : ℂ) • (P x - P y) y‖ +
        ‖((ψ x - ψ y : ℝ) : ℂ) • P y y‖ := norm_add₃_le
    _ ≤ B * ‖x - y‖ + (L * ‖x - y‖) * R + (K * ‖x - y‖) * (B * R) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- Before applying a cutoff, the error from lifting the old field is
bounded and Lipschitz, with both bounds proportional to the chosen splitting
tolerance. The estimates are independent of the padding dimension. -/
theorem exists_lifted_endpoint_field {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E →L[ℂ] E} {e : E} {d : ℕ} {δ η : ℝ}
    (step : ZeroMiddleStep p t e d δ η) (hη : 0 ≤ η)
    (P : E → SquareIdeal t) {B L : ℝ} (hB : ∀ x, ‖P x‖ ≤ B)
    (hL : 0 ≤ L) (hLip : ∀ x y, ‖P x - P y‖ ≤ L * ‖x - y‖) :
    let V := Slots p (Fin (step.N + 1)) E
    let R : V → (V →L[ℂ] V) := fun z =>
      KomorebiLp.FiniteSplit.endpoints (P (z 0)).val (P (z (Fin.last step.N))).val
    ∃ Q : V → (V →L[ℂ] V),
      (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ Q z = aeval step.act f) ∧
      (∀ z, ‖Q z - R z‖ ≤ 2 * η * B) ∧
      ∀ z z', ‖(Q z - R z) - (Q z' - R z')‖ ≤ 2 * η * L * ‖z - z'‖ := by
  dsimp only
  let U (z : Slots p (Fin (step.N + 1)) E) := (P (z 0), P (z (Fin.last step.N)))
  let D := (leftAction (N := step.N) (p := p) t).comp (LinearMap.fst ℂ _ _) +
    (rightAction (N := step.N) (p := p) t).comp (LinearMap.snd ℂ _ _)
  have hD (u : SquareIdeal t × SquareIdeal t) :
      D u = KomorebiLp.FiniteSplit.endpoints u.1.val u.2.val := by
    change KomorebiLp.FiniteSplit.endpoints (N := step.N) (p := p) u.1.val 0 +
      KomorebiLp.FiniteSplit.endpoints 0 u.2.val = _
    simpa using (endpoints_add (N := step.N) (p := p) u.1.val 0 0 u.2.val).symm
  have herror (u : SquareIdeal t × SquareIdeal t) :
      ‖(step.lift - D) u‖ ≤ η * (‖u.1‖ + ‖u.2‖) := by
    change ‖step.lift u - D u‖ ≤ _
    rw [hD]
    exact step.lift_error u.1 u.2
  refine ⟨fun z => step.lift (U z), fun z => step.lift_orderTwo (U z), ?_, ?_⟩
  · intro z
    rw [← hD (U z)]
    apply (herror (U z)).trans
    calc
      _ ≤ η * (B + B) := mul_le_mul_of_nonneg_left
        (add_le_add (hB (z 0)) (hB (z (Fin.last step.N)))) hη
      _ = _ := by ring
  · intro z z'
    rw [← hD (U z), ← hD (U z')]
    change ‖(step.lift - D) (U z) - (step.lift - D) (U z')‖ ≤ _
    rw [← map_sub]
    have hslot (i : Fin (step.N + 1)) : ‖P (z i) - P (z' i)‖ ≤ L * ‖z - z'‖ :=
      (hLip (z i) (z' i)).trans <|
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (z - z') i) hL
    refine (herror (U z - U z')).trans ?_
    change η * (‖P (z 0) - P (z' 0)‖ +
      ‖P (z (Fin.last step.N)) - P (z' (Fin.last step.N))‖) ≤ _
    calc
      _ ≤ η * (L * ‖z - z'‖ + L * ‖z - z'‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hslot 0) (hslot (Fin.last step.N))) hη
      _ = _ := by ring

/-- A bounded-support Lipschitz target in the last slot can be interpolated
by an order-two field whenever the target vanishes for small first coordinates.
Both the uniform and Lipschitz residual bounds are arbitrary. -/
theorem exists_endpoint_target_field {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {t : E →L[ℂ] E} {e : E} {d : ℕ} (hd : 0 < d) {δ η : ℝ}
    (step : ZeroMiddleStep p t e d δ η)
    {H : Slots p (Fin (step.N + 1)) E → Slots p (Fin (step.N + 1)) E}
    {LH : ℝ≥0} (hH : LipschitzWith LH H)
    {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → H z = 0)
    {a : ℝ} (ha : 0 < a) (hfirst : ∀ z, ‖z 0‖ < a → H z = 0)
    (hlast : ∀ z, ∃ v : E, H z = PiLp.single p (Fin.last step.N) v)
    {ε : ℝ} (hε : 0 < ε) :
    let V := Slots p (Fin (step.N + 1)) E
    ∃ P : V → (V →L[ℂ] V),
      (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ P z = aeval step.act f) ∧
      (∃ L : ℝ≥0, LipschitzWith L P) ∧
      (∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → P z = 0) ∧
      (∀ z, ‖P z z - H z‖ ≤ ε) ∧
      LipschitzWith (Real.toNNReal ε) (fun z => P z z - H z) := by
  let k := d * d - 1
  have hd' : 0 < d * d := Nat.mul_pos hd hd
  have hk : k + 1 = d * d := by dsimp [k]; omega
  have hk₂ : 2 * k + 2 = 2 * (d * d) := by omega
  have hnil : IsNilpotent step.act := ⟨_, step.nilpotent⟩
  have hcyc := step.span_powers
  have havoid : ∀ z ∈ tsupport H,
      z ∉ LinearMap.range ((step.act ^ (k + 1)).toLinearMap) := by
    simpa only [hk] using step.support_avoids_first_range H ha hfirst
  have hval : ∀ z, H z ∈ LinearMap.range ((step.act ^ (2 * k + 2)).toLinearMap) := by
    intro z
    obtain ⟨v, hv⟩ := hlast z
    rw [hk₂, hv]
    exact step.last_range v
  let τ := ε / (1 + ‖step.act‖)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨P, hP, hLip, hSupp, hError, hDiff⟩ :=
    interpolate_orderTwo hnil ⟨PiLp.single p 0 e, hcyc⟩ k hH hR havoid hval hτ
  have hscale : ‖step.act‖ * τ ≤ ε := by
    calc
      _ ≤ (1 + ‖step.act‖) * τ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hτ.le
      _ = ε := by dsimp [τ]; field_simp
  refine ⟨P, hP, hLip, hSupp, fun z => (hError z).trans hscale, ?_⟩
  apply LipschitzWith.weaken hDiff
  exact_mod_cast show (‖step.act‖₊ : ℝ) * (Real.toNNReal τ : ℝ) ≤
      (Real.toNNReal ε : ℝ) by
    simpa only [coe_nnNorm, Real.coe_toNNReal _ hτ.le, Real.coe_toNNReal _ hε.le] using hscale

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_endpoint_target_field
#print axioms KomorebiAtomic.exists_lifted_endpoint_field
#print axioms KomorebiAtomic.cutoff_evaluation_lipschitz
