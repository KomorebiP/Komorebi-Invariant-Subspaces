import TransitiveOperators.SeqSpace.RecordCyclic

/-! The weighted group error implies cyclicity without any assumptions about
resolvents, spectra, or the construction of the finite successors. The scalar
weight certificates and truncation lemmas are from Lin's sequence towers. -/

noncomputable section

open Filter Topology
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ}
variable {tower : SeqTower p α ω}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {embedding : TowerEmbedding tower.J X}

/-- The group error of the weighted recurrence, with `S` an upper bound on the
norms of all finite sections of the difference tail. -/
def weightedGroupError (π : tower.Truncation embedding) (b : ∀ N, tower.E N)
    (ε : ℕ → ℝ) (N : ℕ) (x : X) (S : ℝ) : ℝ :=
  (∑' i, ε (N + i)) +
    (2 * pw p (kapW α N)⁻¹ * tower.ny N (b N) + ∑' i, ε (N + i)) * S +
    2 * ‖b N‖ * (∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m) +
    tower.ny N (b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1)

/-- Use eventual nonzero readings and the four terms of the weighted group
estimate to put every recurrent dense target in the closed orbit. -/
theorem isTransitive_of_weighted_group_bound (π : tower.Truncation embedding)
    (hw : SeqWeights p α ω) (T : X →L[ℂ] X) (b : ∀ N, tower.E N)
    (F : ℕ → ℕ → X → X) (ε : ℕ → ℝ) (hε : Summable ε) (hε₀ : ∀ n, 0 ≤ ε n)
    (hrecur : ∀ n, ∃ D : Set (tower.E n), Dense D ∧
      ∀ y ∈ D, ∀ n₀, ∃ K ≥ n₀, b (n + K) = Jpow tower.J n K y)
    (horbit : ∀ N x, Tendsto (fun m => Metric.infDist (F N m x) (cyclicSubspace T x : Set X))
      atTop (𝓝 0))
    (hgroup : ∀ (N : ℕ) (x : X) (S : ℝ), ‖x‖ ≤ (N : ℝ) + 2 → 1 ≤ tower.ny N (π.π N x) →
      (∀ K, secNorm p (fun m => ω m * π.diffSeq x m) N K ≤ S) →
      ∀ᶠ m in atTop, ‖F N m x - embedding.ι N (b N)‖ ≤ weightedGroupError π b ε N x S) :
    IsTransitive T := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro x₀ hx₀
  obtain ⟨c, hc, hread₀⟩ := π.exists_le_ny_π hw hx₀
  set x : X := ((c⁻¹ : ℝ) : ℂ) • x₀ with hx
  have hcyc : cyclicSubspace T x ≤ cyclicSubspace T x₀ :=
    cyclicSubspace_le (isClosed_cyclicSubspace T x₀)
      (fun y hy => apply_mem_cyclicSubspace T x₀ hy)
      ((cyclicSubspace T x₀).smul_mem _ (mem_cyclicSubspace_self T x₀))
  have hread : ∀ᶠ N in atTop, 1 ≤ tower.ny N (π.π N x) := by
    filter_upwards [hread₀] with N hN
    rw [hx, map_smul, tower.ny_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hc), ← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
    exact hN
  have hsize : ∀ᶠ N : ℕ in atTop, ‖x‖ ≤ (N : ℝ) + 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with N hN
    have hcast : (n : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  choose D hD htargets using hrecur
  obtain ⟨κ₀, hκ₀, hκ⟩ := hw.kap_lower
  have htailT : Tendsto (fun N => ∑' i, ε (N + i)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using (tendsto_sum_nat_add ε)
  have htailLe (N : ℕ) : (∑' i, ε (N + i)) ≤ ∑' i, ε i := by
    have hsum := hε.sum_add_tsum_nat_add N
    rw [show (∑' i, ε (N + i)) = ∑' i, ε (i + N) by simp [Nat.add_comm], ← hsum]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hε₀ i))
  have hsub : ∀ n, ∀ y ∈ D n, embedding.ι n y ∈ cyclicSubspace T x := by
    intro n y hy
    apply ((isClosed_cyclicSubspace T x).mem_iff_infDist_zero
      ⟨0, (cyclicSubspace T x).zero_mem⟩).2
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) Metric.infDist_nonneg
    let C := 2 * pw p κ₀⁻¹ * tower.ny n y + ∑' i, ε i
    have hC : 0 ≤ C := by
      exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (pw_nonneg p (inv_nonneg.2 hκ₀.le)))
        (tower.ny_nonneg n y)) (tsum_nonneg hε₀)
    let s := e / (5 * (C + 1))
    have hs : 0 < s := by dsimp [s]; positivity
    have hCs : C * s ≤ e / 5 := by dsimp [s]; field_simp; nlinarith
    obtain ⟨N₀, hN₀⟩ := exists_secNorm_le (π.memℓp_diffSeq x) (π.tendsto_diffSeq x) hs
    have h1 := htailT.eventually_lt_const (show 0 < e / 5 by positivity)
    have h2 := ((hw.read (π.diffSeq x) (π.diffSeq_nonneg x) (π.memℓp_diffSeq x)
      (π.tendsto_diffSeq x)).const_mul (2 * ‖y‖))
    have h2' := h2.eventually_lt_const (show 2 * ‖y‖ * 0 < e / 5 by simp; positivity)
    have h3 := (hw.target.const_mul (tower.ny n y))
    have h3' := h3.eventually_lt_const (show tower.ny n y * 0 < e / 5 by simp; positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h1.and (h2'.and (h3'.and (hread.and hsize))))
    obtain ⟨K, hK, hb⟩ := htargets n y hy (max N₀ N₁)
    let N := n + K
    have hN₀' : N₀ ≤ N := (le_max_left _ _).trans (hK.trans (Nat.le_add_left K n))
    have hN₁' : N₁ ≤ N := (le_max_right _ _).trans (hK.trans (Nat.le_add_left K n))
    obtain ⟨he1, he2, he3, hreadN, hsizeN⟩ := hN₁ N hN₁'
    have htarget : embedding.ι N (b N) = embedding.ι n y := by rw [hb, embedding.ι_Jpow]
    have hnorm : ‖b N‖ = ‖y‖ := by rw [hb, LinearIsometry.norm_map]
    have hny : tower.ny N (b N) = tower.ny n y := by rw [hb, tower.ny_Jpow]
    have hscale : pw p (kapW α N)⁻¹ ≤ pw p κ₀⁻¹ :=
      Real.rpow_le_rpow (inv_nonneg.2 (kapW_pos hw.α_pos hw.α_lt_one N).le)
        (inv_anti₀ hκ₀ (hκ N)) (by positivity)
    have hmul : (2 * pw p (kapW α N)⁻¹ * tower.ny N (b N) + ∑' i, ε (N + i)) * s ≤ C * s := by
      apply mul_le_mul_of_nonneg_right _ hs.le
      rw [hny]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale zero_le_two)
          (tower.ny_nonneg n y)) (htailLe N)
    have hbudget : weightedGroupError π b ε N x s < e := by
      unfold weightedGroupError
      rw [hnorm, hny]
      rw [hny] at hmul
      linarith
    have happrox := hgroup N x s hsizeN hreadN (hN₀ N hN₀')
    have hdist : Metric.infDist (embedding.ι N (b N)) (cyclicSubspace T x : Set X) ≤
        0 + weightedGroupError π b ε N x s := by
      apply ge_of_tendsto ((horbit N x).add_const _)
      filter_upwards [happrox] with m hm
      refine Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl ?_)
      rw [dist_comm, dist_eq_norm]
      exact hm
    rw [htarget] at hdist
    exact hdist.trans_lt (by simpa using hbudget)
  have hdense : Dense (⋃ n, embedding.ι n '' D n) := by
    refine dense_closure.1 (embedding.dense.mono (Set.iUnion_subset fun n => ?_))
    rintro _ ⟨y, rfl⟩
    exact closure_mono (Set.subset_iUnion (fun i => embedding.ι i '' D i) n)
      (image_closure_subset_closure_image (embedding.ι n).continuous
        ⟨y, by rw [(hD n).closure_eq]; trivial, rfl⟩)
  have htargetsSub : (⋃ n, embedding.ι n '' D n) ⊆ (cyclicSubspace T x : Set X) := by
    refine Set.iUnion_subset fun n => ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hsub n y hy
  have hclosed := closure_minimal htargetsSub (isClosed_cyclicSubspace T x)
  rw [hdense.closure_eq] at hclosed
  exact eq_top_iff.2 fun y _ => hcyc (hclosed (Set.mem_univ y))

end KomorebiAtomic

#print axioms KomorebiAtomic.isTransitive_of_weighted_group_bound
