import KomorebiLp.AtomicBlocks
import KomorebiLp.AtomicTransport
import KomorebiLp.AtomicLinearSplit
import KomorebiLp.FiniteCoupling

/-! The finite signed successor for the weighted atomic recurrence. -/

namespace KomorebiLp.AtomicFinite

open Polynomial SlotOperators FiniteSplit AtomicBlocks AtomicTransport AtomicLinearSplit
open scoped ENNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A cyclic extension with a zero-middle reference, independent square-ideal
lifts on the endpoints, and the two power flags used for interpolation. -/
structure ZeroMiddleStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : E →L[𝕜] E)
    (e : E) (d : ℕ) (δ η : ℝ) where
  N : ℕ
  large : 3 * d ≤ N + 1
  act : BlockMap N p 𝕜 E
  basis : Module.Basis (Fin (d * (N + 1))) 𝕜 (Slots p (Fin (N + 1)) E)
  basis_eq : ∀ i, basis i = (act ^ i.val) (PiLp.single p 0 e)
  nilpotent : act ^ (d * (N + 1)) = 0
  near : ‖act - endpoints t t‖ ≤ δ
  lift : (SquareIdeal t × SquareIdeal t) →ₗ[𝕜] BlockMap N p 𝕜 E
  lift_mem : ∀ u, lift u ∈ SquareIdeal act
  lift_error : ∀ A B : SquareIdeal t,
    ‖lift (A, B) - endpoints A.val B.val‖ ≤ η * (‖A‖ + ‖B‖)
  first_zero : ∀ x, (act ^ (d * d)) x 0 = 0
  last_range : ∀ v : E, ∃ u, (act ^ (2 * (d * d))) u = PiLp.single p (Fin.last N) v

set_option maxHeartbeats 1500000 in
/-- Both tolerances are prescribed before choosing the size of the grid. -/
theorem exists_zero_middle_step [Nontrivial E] [FiniteDimensional 𝕜 E] (hp : p ≠ ⊤)
    (t : E →L[𝕜] E) (ht : ‖t‖ < 1) (e : E) {d : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) 𝕜 E) (hb : ∀ i, b i = (t ^ i.val) e) (hnil : t ^ d = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Nonempty (ZeroMiddleStep p t e d δ η) := by
  classical
  let s := δ / (2 * (1 + ‖t‖))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsbound : ‖(s : 𝕜) • t‖ ≤ δ / 2 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hs]
    calc
      _ ≤ s * (1 + ‖t‖) := by gcongr; linarith
      _ = δ / 2 := by dsimp [s]; field_simp
  obtain ⟨L, hL⟩ := exists_rescale_cyclic_block t e b hb hnil (s : 𝕜) (by exact_mod_cast hs.ne')
  let G := max 1 ‖L.toContinuousLinearMap‖ * max 1 ‖L.symm.toContinuousLinearMap‖
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨C, hC, hsplit⟩ := exists_linear_split_budget hp t ht.le hd hnil
  let τ := min (1 / 3) (min ((1 - ‖t‖) / 2) (min (δ / (2 * (1 + G))) (η / (1 + G * C))))
  have hτ : 0 < τ := by
    dsimp [τ]
    have : 0 < 1 - ‖t‖ := sub_pos.mpr ht
    positivity
  have hτ₁ : τ ≤ 1 / 3 := min_le_left _ _
  have hτ₂ : τ ≤ (1 - ‖t‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτδ : τ ≤ δ / (2 * (1 + G)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτη : τ ≤ η / (1 + G * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGτ : G * τ ≤ δ / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (1 + G))).mp hτδ
    nlinarith
  have hGCτ : G * (C * τ) ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + G * C)).mp hτη
    nlinarith
  obtain ⟨mid, hlarge, hsize, hsmall, hproduct⟩ := exists_padded_multipliers d (3 * d) hd τ hτ
  let m := MultiplierBlock.from_ordered hp t hnil hd ht.le hτ mid hsize hsmall hproduct
  have hN : 3 * d ≤ m.N + 1 := by
    change 3 * d ≤ OrderedBlocks.size (OrderedBlocks.withEndpoints mid) - 1 + 1
    rw [OrderedBlocks.withEndpoints_size]
    omega
  obtain ⟨S, ε, hε, hnear, hseam, hnilS, c, hc⟩ :=
    FiniteCoupling.sew_multiplier_of_bound t e b hb hd hnil hτ hτ m
  have hS : ‖S‖ ≤ 1 := by
    calc
      _ = ‖(S - replicate t) + replicate t‖ := by rw [sub_add_cancel]
      _ ≤ ‖S - replicate t‖ + ‖(replicate t : BlockMap m.N p 𝕜 E)‖ := norm_add_le _ _
      _ ≤ τ + ‖t‖ :=
        add_le_add hnear (norm_diag_le hp _ ‖t‖ (norm_nonneg _) fun _ => le_rfl)
      _ ≤ 1 := by linarith
  obtain ⟨P, hPmem, hPerr⟩ := hsplit hτ hτ₁ m S hS hnear hε hseam
  obtain ⟨hfirst, hlast⟩ := FiniteCoupling.endpoint_annihilation t hnil m S ε hseam
  let keep (i : Fin (m.N + 1)) := i = 0 ∨ i = Fin.last m.N
  let F := transport (p := p) keep L
  let J : BlockMap m.N p 𝕜 E := slotScale keep L
  let K : BlockMap m.N p 𝕜 E := slotScale keep L.symm
  have hJK : J * K = 1 := slotScale_inverse keep L
  have hKJ : K * J = 1 := by simpa [J, K] using slotScale_inverse (p := p) keep L.symm
  have hJ (x) : J (K x) = x := DFunLike.congr_fun hJK x
  have hK (x) : K (J x) = x := DFunLike.congr_fun hKJ x
  let Jlin : Slots p (Fin (m.N + 1)) E ≃ₗ[𝕜] Slots p (Fin (m.N + 1)) E :=
    { J.toLinearMap with invFun := K, left_inv := hK, right_inv := hJ }
  have hpow (r : ℕ) (x : Slots p (Fin (m.N + 1)) E) : (F S ^ r) (J x) = J ((S ^ r) x) := by
    rw [← map_pow]
    change (J * S ^ r * K) (J x) = _
    simp only [mul_apply_eq_comp, hK]
  have hsingle (i : Fin (m.N + 1)) (hi : keep i) (v : E) :
      J (PiLp.single p i v) = PiLp.single p i v := by
    ext j
    change slotScale keep L (PiLp.single p i v) j = _
    rw [slotScale_apply]
    by_cases hj : keep j
    · rw [ite_eq_left hj]
    · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [hj, hji]
  have hFend (A B : E →L[𝕜] E) : F (endpoints A B) = endpoints A B := by
    apply transport_supported
    intro i hi
    have h₀ : i ≠ 0 := fun h => hi (Or.inl h)
    have h₁ : i ≠ Fin.last m.N := fun h => hi (Or.inr h)
    simp [h₀, h₁]
  have hreference : F (replicate t) - endpoints t t =
      (diag (fun i => if keep i then 0 else (s : 𝕜) • t) : BlockMap m.N p 𝕜 E) := by
    change transport keep L (replicate t) - endpoints t t = _
    rw [transport_replicate keep L t (s : 𝕜) hL]
    ext x i
    simp only [endpoints, sub_apply, PiLp.sub_apply, diag_apply]
    by_cases h₀ : i = 0
    · simp [keep, h₀]
    by_cases h₁ : i = Fin.last m.N
    · simp [keep, h₁]
    · simp [keep, h₀, h₁]
  have hFnear : ‖F S - endpoints t t‖ ≤ δ := by
    calc
      _ = ‖(F S - F (replicate t)) + (F (replicate t) - endpoints t t)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖F (S - replicate t)‖ + ‖F (replicate t) - endpoints t t‖ := by
        rw [map_sub]
        exact norm_add_le _ _
      _ ≤ G * τ + δ / 2 := by
        apply add_le_add
        · exact (norm_transport_le hp keep L _).trans (mul_le_mul_of_nonneg_left hnear hG)
        · rw [hreference]
          apply norm_diag_le hp _ (δ / 2) (by positivity)
          intro i
          by_cases hi : keep i
          · simpa [hi] using (show 0 ≤ δ / 2 by positivity)
          · simpa only [hi, ite_false] using hsbound
      _ ≤ δ := by linarith
  refine ⟨⟨m.N, hN, F S, c.map Jlin, ?_, ?_, hFnear, F.toLinearMap.comp P, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [Module.Basis.map_apply, hc]
    change J ((S ^ i.val) (PiLp.single p 0 e)) = _
    rw [← hpow, hsingle 0 (Or.inl rfl)]
  · rw [← map_pow, hnilS, map_zero]
  · intro u
    obtain ⟨q, hq⟩ := hPmem u
    change F (P u) ∈ SquareIdeal (F S)
    refine ⟨q, ?_⟩
    rw [CoefficientBudget.squareEval_apply, Polynomial.aeval_algHom_apply, ← hq,
      CoefficientBudget.squareEval_apply]
  · intro A B
    change ‖F (P (A, B)) - endpoints A.val B.val‖ ≤ _
    rw [← hFend A.val B.val, ← map_sub]
    calc
      _ ≤ G * ‖P (A, B) - endpoints A.val B.val‖ := norm_transport_le hp keep L _
      _ ≤ G * (C * τ * (‖A‖ + ‖B‖)) := mul_le_mul_of_nonneg_left (hPerr A B) hG
      _ = (G * (C * τ)) * (‖A‖ + ‖B‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGCτ (by positivity)
  · intro x
    rw [← map_pow]
    change transport keep L (S ^ (d * d)) x 0 = _
    rw [transport_apply, ite_eq_left (show keep 0 from Or.inl rfl), hfirst]
  · intro v
    have hlen : d * d + 2 * (d * d) ≤ d * (m.N + 1) := by
      calc
        _ = d * (3 * d) := by ring
        _ ≤ _ := Nat.mul_le_mul_left d hN
    obtain ⟨u, hu⟩ := mem_power_range_of_killed S hnilS _ c hc hlen (hlast v)
    refine ⟨J u, ?_⟩
    rw [hpow, hu, hsingle _ (Or.inr rfl)]

namespace ZeroMiddleStep

variable {t : E →L[𝕜] E} {e : E} {d : ℕ} {δ η : ℝ}
variable (step : ZeroMiddleStep p t e d δ η)

/-- A movement tolerance that fits inside the old contraction reserve
also makes the new operator a strict contraction. -/
theorem norm_lt_one (hp : p ≠ ⊤) (h : ‖t‖ + δ < 1) : ‖step.act‖ < 1 := by
  calc
    _ = ‖(step.act - endpoints t t) + endpoints t t‖ := by rw [sub_add_cancel]
    _ ≤ ‖step.act - endpoints t t‖ + ‖(endpoints t t : BlockMap step.N p 𝕜 E)‖ :=
      norm_add_le _ _
    _ ≤ δ + ‖t‖ := add_le_add step.near
      (norm_endpoints_le hp _ _ _ (norm_nonneg _) le_rfl le_rfl)
    _ < 1 := by linarith

/-- Express the split lift by a polynomial with its first two coefficients
zero, as required by the recurrence. -/
theorem lift_orderTwo (u : SquareIdeal t × SquareIdeal t) :
    ∃ f : 𝕜[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ step.lift u = aeval step.act f := by
  obtain ⟨q, hq⟩ := step.lift_mem u
  have hcoeff := (X_pow_dvd_iff (f := (X : 𝕜[X]) ^ 2 * q)).mp ⟨q, rfl⟩
  exact ⟨X ^ 2 * q, hcoeff 0 (by omega), hcoeff 1 (by omega),
    hq.symm.trans (CoefficientBudget.squareEval_apply _ _)⟩

/-- The cyclic-basis certificate yields the spanning hypothesis used for
polynomial interpolation. -/
theorem span_powers :
    Submodule.span 𝕜 (Set.range fun j : ℕ => (step.act ^ j) (PiLp.single p 0 e)) = ⊤ := by
  apply top_unique
  rw [← step.basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.val, (step.basis_eq i).symm⟩

/-- A target field that vanishes when the first coordinate is small has
closed support disjoint from the input range flag. -/
theorem support_avoids_first_range
    (H : Slots p (Fin (step.N + 1)) E → Slots p (Fin (step.N + 1)) E)
    {a : ℝ} (ha : 0 < a) (hH : ∀ z, ‖z 0‖ < a → H z = 0) :
    ∀ z ∈ tsupport H,
      z ∉ LinearMap.range ((step.act ^ (d * d)).toLinearMap) := by
  have hsubset : tsupport H ⊆ {z | a ≤ ‖z 0‖} := by
    have hc : Continuous (fun z : Slots p (Fin (step.N + 1)) E => ‖z 0‖) :=
      ((PiLp.proj (𝕜 := 𝕜) p (fun _ : Fin (step.N + 1) => E)
        (0 : Fin (step.N + 1))).continuous).norm
    apply closure_minimal _ (isClosed_le continuous_const hc)
    intro z hz
    exact le_of_not_gt fun h => hz (hH z h)
  intro z hz hmem
  obtain ⟨u, rfl⟩ := hmem
  have h := hsubset hz
  change a ≤ ‖(step.act ^ (d * d)) u 0‖ at h
  rw [step.first_zero, norm_zero] at h
  exact ha.not_ge h

end ZeroMiddleStep

end KomorebiLp.AtomicFinite

#print axioms KomorebiLp.AtomicFinite.exists_zero_middle_step
#print axioms KomorebiLp.AtomicFinite.ZeroMiddleStep.norm_lt_one
#print axioms KomorebiLp.AtomicFinite.ZeroMiddleStep.lift_orderTwo
#print axioms KomorebiLp.AtomicFinite.ZeroMiddleStep.span_powers
#print axioms KomorebiLp.AtomicFinite.ZeroMiddleStep.support_avoids_first_range
