import KomorebiAtomicGroups

/-!
Adapted from Yongxi Lin's transitive-operators, commit
370686330be62860af62527c9f4aa1683fb56afe, SeqSpace/RecordCyclic.lean.
The upstream code is licensed under the Apache License, Version 2.0.
This version extracts the telescoping proof to a recurrence record with
no operators, so it can serve as an input to the signed zero-middle tower.
See LICENSE-Lin-Apache-2.0.txt.
-/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The finite data used by the weighted group estimate. -/
structure AtomicGroupRecurrence (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) where
  tower : SeqTower p α ω
  ε : ℕ → ℝ
  ε_nonneg : ∀ n, 0 ≤ ε n
  ρ : ℕ → ℝ
  b : ∀ N, tower.E N
  F : ∀ N K, tower.E (N + K) → tower.E (N + K)
  F_zero : ∀ N z, F N 0 z = 0
  approx : ∀ N K (z : tower.E (N + K + 1)), ‖z‖ ≤ ρ (N + K + 1) →
    ‖F N (K + 1) z - (tower.step (N + K)).dmap (F N K) z - tower.grpH b N K z‖ ≤ ε (N + K + 1)
  diff : tower.DiffIneq b ε F

/-! ### Auxiliary facts on finite `ℓ^p` norms and the weights -/

section aux

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem toReal_pos_of_ne_top' (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

private theorem abs_le_norm_toLp' {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p f) i

private theorem norm_toLp_top_le' {ι : Type*} [Fintype ι] {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |f i| ≤ M) : ‖(WithLp.toLp ⊤ f : PiLp ⊤ (fun _ : ι => ℝ))‖ ≤ M := by
  rw [PiLp.norm_toLp]
  exact (pi_norm_le_iff_of_nonneg hM).2 fun i => by simpa [Real.norm_eq_abs] using h i

/-- The norm of `ℓ^p(ι)` is monotone in the moduli of the entries. -/
private theorem norm_toLp_le_of_abs_le {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, |f i| ≤ |g i|) :
    ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ ≤
      ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact norm_toLp_top_le' (norm_nonneg _) fun i => (h i).trans (abs_le_norm_toLp' g i)
  · have hP := toReal_pos_of_ne_top' hp
    rw [PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP]
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (by positivity)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hP.le) (by positivity)

private theorem norm_toLp_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (g : ι → ℝ) :
    ‖(WithLp.toLp p (fun i => c * g i) : PiLp p (fun _ : ι => ℝ))‖ =
      c * ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  have h : (fun i => c * g i) = c • g := rfl
  rw [h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

/-- The steps of group `N` reindexed from `0`. -/
private theorem sum_Icc_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc N (2 * N), g m = ∑ i ∈ Finset.range (N + 1), g (N + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * N + 1 - N = N + 1 by omega]

private theorem pw_inv (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) : pw p a⁻¹ = (pw p a)⁻¹ :=
  Real.inv_rpow ha _

end aux

/-! ### Facts on sequence towers -/

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω) {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔗.J X}

/-- `blockSum`, placed in `X`, is the sum of its terms. -/
private theorem ι_blockSum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) (K : ℕ) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) ((𝔗.step (N + i)).tri (y i) 0 0) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    exact map_zero _
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    show 𝔈.ι (N + K + 1) (𝔗.J (N + K) (𝔗.blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0) = _
    rw [map_add, 𝔈.ι_J]

/-- Terms vanishing from `n` on do not change `blockSum` in `X`. -/
private theorem ι_blockSum_eq_of_le (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) {n : ℕ}
    (hy : ∀ i, n ≤ i → y i = 0) {K : ℕ} (hK : n ≤ K) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) = 𝔈.ι (N + n) (𝔗.blockSum N y n) := by
  rw [ι_blockSum, ι_blockSum]
  symm
  refine Finset.sum_subset (Finset.range_mono hK) fun i _ hin => ?_
  rw [hy i (by simpa using hin), SeqStep.tri_zero, map_zero]

/-- The repeated last slot of a truncation is the earlier truncation. -/
private theorem down_π (π : 𝔗.Truncation 𝔈) (N : ℕ) (x : X) (K : ℕ) :
    𝔗.down N K (π.π (N + K) x) = π.π N x := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show 𝔗.down N K ((𝔗.step (N + K)).lst (π.π (N + K + 1) x)) = π.π N x
    rw [π.lst_π, ih]

/-- `DF (u, c, v) = J F v + (F u - F v, 0, 0)`. -/
private theorem dmap_eq {m : ℕ} (G : 𝔗.E m → 𝔗.E m) (z : 𝔗.E (m + 1)) :
    (𝔗.step m).dmap G z = 𝔗.J m (G ((𝔗.step m).lst z)) +
      (𝔗.step m).tri (G ((𝔗.step m).fst z) - G ((𝔗.step m).lst z)) 0 0 := by
  rw [SeqStep.dmap, J_apply, ← SeqStep.tri_add, add_sub_cancel, add_zero, add_zero]

/-- `(0, 0, v) = J v - (v, 0, 0)`. -/
private theorem tri_zero_zero {m : ℕ} (v : 𝔗.E m) :
    (𝔗.step m).tri 0 0 v = 𝔗.J m v - (𝔗.step m).tri v 0 0 := by
  rw [J_apply, ← SeqStep.tri_sub]
  simp only [sub_self, sub_zero]

end SeqTower

namespace AtomicGroupRecurrence

open TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔯 : AtomicGroupRecurrence p α ω)

/-- The Lipschitz constant `C_b` of group `N` through level `N + K`. -/
def lipC (N K : ℕ) : ℝ :=
  2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1)

/-- The group maps are Lipschitz in the auxiliary norm with constant `lipC`. -/
theorem ny_F_sub_le (N K : ℕ) (z z' : 𝔯.tower.E (N + K)) :
    𝔯.tower.ny (N + K) (𝔯.F N K z - 𝔯.F N K z') ≤ 𝔯.lipC N K * 𝔯.tower.ny (N + K) (z - z') :=
  𝔯.tower.ny_F_sub_le 𝔯.ε_nonneg 𝔯.F_zero 𝔯.diff N K z z'

private theorem lipC_nonneg (N K : ℕ) : 0 ≤ 𝔯.lipC N K := by
  have h1 := pw_nonneg p (inv_nonneg.2 (kapW_pos 𝔯.tower.α_pos 𝔯.tower.α_lt_one N).le)
  have h2 := 𝔯.tower.ny_nonneg N (𝔯.b N)
  have h3 : 0 ≤ ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) :=
    Finset.sum_nonneg fun i _ => 𝔯.ε_nonneg _
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) h2) h3

private theorem lipC_mono (N : ℕ) {i K : ℕ} (h : i ≤ K) : 𝔯.lipC N i ≤ 𝔯.lipC N K :=
  add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => 𝔯.ε_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {𝔈 : TowerEmbedding 𝔯.tower.J X} (π : 𝔯.tower.Truncation 𝔈)

/-! ### The telescoping identity

Along the truncations `x_m = π m x`, write `x_{N+i+1} = (u, c, x_{N+i})`. Summing (ispseq-rec)
over the steps of group `N` gives
`ι F N K (x_{N+K}) = ∑ errors + ι blockSum tv + (∑ cf) ι b - ι blockSum tw`, with the
differences `tv i = F u - F x_{N+i}` and the target corrections `tw i = cf i J^i b` in the
difference coordinates, and the coefficients `cf i = λ φ` of the new terms. -/

/-- The cutoff value of group `N` at step `i` on the truncations of `x`. -/
private def phi (N : ℕ) (x : X) (i : ℕ) : ℝ :=
  cutoff (𝔯.tower.ny N (𝔯.tower.down N i ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))

/-- The coefficient of the target in the new term of group `N` at step `i`. -/
private def cf (N : ℕ) (x : X) (i : ℕ) : ℂ :=
  if i ≤ N then ((lamW α N (N + i) * 𝔯.phi π N x i : ℝ) : ℂ) else 0

/-- The difference of the group map at the two endpoints of step `N + i`. -/
private def tv (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.F N i ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x)) - 𝔯.F N i (π.π (N + i) x)

/-- The correction of the target at step `N + i`. -/
private def tw (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.cf π N x i • Jpow 𝔯.tower.J N i (𝔯.b N)

/-- The error of (ispseq-rec) at step `N + i`. -/
private def terr (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i + 1) :=
  𝔯.F N (i + 1) (π.π (N + i + 1) x) -
    (𝔯.tower.step (N + i)).dmap (𝔯.F N i) (π.π (N + i + 1) x) -
    𝔯.tower.grpH 𝔯.b N i (π.π (N + i + 1) x)

omit [CompleteSpace X] in
private theorem ι_F_eq (N : ℕ) (x : X) (K : ℕ) :
    𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.terr π N x i) +
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tv π N x) K) +
        (∑ i ∈ Finset.range K, 𝔯.cf π N x i) • 𝔈.ι N (𝔯.b N) -
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tw π N x) K) := by
  induction K with
  | zero =>
    rw [𝔯.F_zero, map_zero, Finset.sum_range_zero, Finset.sum_range_zero, zero_smul]
    show (0 : X) = 0 + 𝔈.ι (N + 0) 0 + 0 - 𝔈.ι (N + 0) 0
    simp
  | succ K ih =>
    have hz : (𝔯.tower.step (N + K)).lst (π.π (N + K + 1) x) = π.π (N + K) x := π.lst_π _ x
    have hF : 𝔯.F N (K + 1) (π.π (N + K + 1) x) =
        (𝔯.tower.step (N + K)).dmap (𝔯.F N K) (π.π (N + K + 1) x) +
          𝔯.tower.grpH 𝔯.b N K (π.π (N + K + 1) x) + 𝔯.terr π N x K := by
      simp only [terr]
      abel
    have hD : 𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).dmap (𝔯.F N K) (π.π (N + K + 1) x)) =
        𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) +
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.tv π N x K) 0 0) := by
      rw [𝔯.tower.dmap_eq, map_add, 𝔈.ι_J, hz]
      rfl
    have hG : 𝔈.ι (N + K + 1) (𝔯.tower.grpH 𝔯.b N K (π.π (N + K + 1) x)) =
        𝔯.cf π N x K • 𝔈.ι N (𝔯.b N) -
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.tw π N x K) 0 0) := by
      by_cases hK : K ≤ N
      · set c : ℂ := ((lamW α N (N + K) * 𝔯.phi π N x K : ℝ) : ℂ) with hc
        have hcf : 𝔯.cf π N x K = c := by rw [cf, ite_eq_left hK]
        have hs : (𝔯.tower.step (N + K)).tri (c • Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 =
            c • (𝔯.tower.step (N + K)).tri (Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 := by
          rw [← SeqStep.tri_smul, smul_zero, smul_zero]
        rw [hcf, tw, hcf, hs, SeqTower.grpH, ite_eq_left hK]
        change 𝔈.ι (N + K + 1) (c • (𝔯.tower.step (N + K)).tri 0 0
          (Jpow 𝔯.tower.J N K (𝔯.b N))) = _
        rw [𝔯.tower.tri_zero_zero, smul_sub, map_sub, map_smul, map_smul, 𝔈.ι_J, 𝔈.ι_Jpow]
      · have hcf : 𝔯.cf π N x K = 0 := by rw [cf, ite_eq_right hK]
        rw [SeqTower.grpH, ite_eq_right hK, tw, hcf, zero_smul, zero_smul, SeqStep.tri_zero,
          map_zero, sub_zero]
    have hB : ∀ y : ∀ i, 𝔯.tower.E (N + i),
        𝔈.ι (N + (K + 1)) (𝔯.tower.blockSum N y (K + 1)) =
          𝔈.ι (N + K) (𝔯.tower.blockSum N y K) +
            𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (y K) 0 0) := fun y => by
      show 𝔈.ι (N + K + 1) (𝔯.tower.J (N + K) (𝔯.tower.blockSum N y K) +
        (𝔯.tower.step (N + K)).tri (y K) 0 0) = _
      rw [map_add, 𝔈.ι_J]
    show 𝔈.ι (N + K + 1) (𝔯.F N (K + 1) (π.π (N + K + 1) x)) = _
    rw [hF, map_add, map_add, hD, hG, hB, hB, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_smul]
    abel

omit [CompleteSpace X] in
/-- The difference created at step `N + i`, with the last slot written as the truncation. -/
private theorem diffSeq_eq (N : ℕ) (x : X) (i : ℕ) :
    π.diffSeq x (N + i) = 𝔯.tower.ny (N + i)
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x) - π.π (N + i) x) := by
  rw [SeqTower.Truncation.diffSeq, π.lst_π]

omit [CompleteSpace X] in
/-- The cutoff loss at step `N + i`: `|φ(‖V u‖_Y) - 1| ≤ 2 ν^{-1/p} δ` once
`‖π N x‖_Y ≥ 1`. -/
private theorem abs_phi_sub_one_le (N : ℕ) (x : X) (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) (i : ℕ) :
    |𝔯.phi π N x i - 1| ≤ 2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i)) := by
  have h1 : cutoff (𝔯.tower.ny N (π.π N x)) = 1 := cutoff_eq_one hφ
  rw [phi, ← h1]
  refine (abs_cutoff_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (𝔯.tower.abs_ny_sub_ny_le N _ _).trans ?_
  have hν0 := nuW_pos 𝔯.tower.α_lt_one N (N + i)
  have hν := pw_pos p hν0
  have hd := 𝔯.tower.pw_nuW_mul_ny_down_le N i
    ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x) - π.π (N + i) x)
  rw [← 𝔯.tower.down_π π N x i, ← map_sub, pw_inv p hν0.le, 𝔯.diffSeq_eq π, inv_mul_eq_div,
    le_div_iff₀' hν]
  exact hd

set_option linter.unusedSectionVars false in
/-- **The telescoping estimate** (l. 623–655, 1046–1058, 955–961). -/
theorem norm_ι_F_sub_le (N : ℕ) (x : X) (hρ : ∀ K, ‖x‖ ≤ 𝔯.ρ (N + K + 1))
    (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) (K : ℕ) (hK : N + 1 ≤ K) :
    ‖𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - 𝔈.ι N (𝔯.b N)‖ ≤
      ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) +
        𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K +
        2 * ‖𝔯.b N‖ *
          ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m +
        𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
  have hα0 := 𝔯.tower.α_pos
  have hα1 := 𝔯.tower.α_lt_one
  have hω := 𝔯.tower.ω_pos
  have hlam : ∀ i, 0 ≤ lamW α N (N + i) := fun i => lamW_nonneg hα0 hα1 N (N + i)
  set A := ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.terr π N x i) with hA
  set B := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tv π N x) K) with hB
  set S := ∑ i ∈ Finset.range K, 𝔯.cf π N x i with hS
  set D := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tw π N x) K) with hD
  have hsplit : 𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - 𝔈.ι N (𝔯.b N) =
      A + B + (S - 1) • 𝔈.ι N (𝔯.b N) - D := by
    rw [𝔯.ι_F_eq π N x K, sub_smul, one_smul]
    abel
  -- the errors of (ispseq-rec)
  have e1 : ‖A‖ ≤ ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearIsometry.norm_map]
    exact 𝔯.approx N i _ ((π.norm_le _ x).trans (hρ i))
  -- the differences, in disjoint difference coordinates
  have e2 : ‖B‖ ≤ 𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K := by
    rw [hB, LinearIsometry.norm_map, 𝔯.tower.norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin K => 𝔯.lipC N K * (ω (N + i) * π.diffSeq x (N + i))) :
          PiLp p (fun _ : Fin K => ℝ))‖ := norm_toLp_le_of_abs_le fun i => ?_
      _ = _ := norm_toLp_mul (𝔯.lipC_nonneg N K) _
    have hny := 𝔯.tower.ny_nonneg (N + i) (𝔯.tv π N x i)
    have hd := π.diffSeq_nonneg x (N + i)
    have hL := 𝔯.lipC_nonneg N K
    rw [abs_of_nonneg (mul_nonneg (hω _).le hny),
      abs_of_nonneg (mul_nonneg hL (mul_nonneg (hω _).le hd))]
    have h1 : 𝔯.tower.ny (N + i) (𝔯.tv π N x i) ≤ 𝔯.lipC N i * π.diffSeq x (N + i) := by
      rw [𝔯.diffSeq_eq π]
      exact 𝔯.ny_F_sub_le N i _ _
    have h2 : 𝔯.tower.ny (N + i) (𝔯.tv π N x i) ≤ 𝔯.lipC N K * π.diffSeq x (N + i) :=
      h1.trans (mul_le_mul_of_nonneg_right (𝔯.lipC_mono N i.isLt.le) hd)
    calc ω (N + i) * 𝔯.tower.ny (N + i) (𝔯.tv π N x i)
        ≤ ω (N + i) * (𝔯.lipC N K * π.diffSeq x (N + i)) :=
          mul_le_mul_of_nonneg_left h2 (hω _).le
      _ = 𝔯.lipC N K * (ω (N + i) * π.diffSeq x (N + i)) := by ring
  -- the cutoff loss
  have e3 : ‖(S - 1) • 𝔈.ι N (𝔯.b N)‖ ≤ 2 * ‖𝔯.b N‖ *
      ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m := by
    have hS' : S = ((∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i : ℝ) : ℂ) := by
      rw [hS, ← Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [cf, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · rw [cf, ite_eq_right]
        simpa using hi
    have hsum1 : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) = 1 := by
      rw [← sum_Icc_eq_sum_range (fun m => lamW α N m)]
      exact sum_lamW hα0 hα1 N
    have heq : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i - 1 =
        ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * (𝔯.phi π N x i - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    have habs : |∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i - 1| ≤
        ∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i))) := by
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlam i)]
      exact mul_le_mul_of_nonneg_left (𝔯.abs_phi_sub_one_le π N x hφ i) (hlam i)
    rw [hS', ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, LinearIsometry.norm_map,
      sum_Icc_eq_sum_range (fun m => lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m)]
    calc _ ≤ (∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i)))) *
            ‖𝔯.b N‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  -- the target corrections, in disjoint difference coordinates
  have hw0 : ∀ i, N + 1 ≤ i → 𝔯.tw π N x i = 0 := fun i hi => by
    rw [tw, cf, ite_eq_right (by omega), zero_smul]
  have e4 : ‖D‖ ≤ 𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
    have hb := 𝔯.tower.ny_nonneg N (𝔯.b N)
    rw [hD, 𝔯.tower.ι_blockSum_eq_of_le N _ hw0 hK, LinearIsometry.norm_map,
      𝔯.tower.norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin (N + 1) =>
          𝔯.tower.ny N (𝔯.b N) * (lamW α N (N + i) * ω (N + i))) :
          PiLp p (fun _ : Fin (N + 1) => ℝ))‖ := norm_toLp_le_of_abs_le fun i => ?_
      _ = _ := norm_toLp_mul hb _
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have hφ0 := cutoff_nonneg (𝔯.tower.ny N (𝔯.tower.down N i
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))
    have hφ1 := cutoff_le_one (𝔯.tower.ny N (𝔯.tower.down N i
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))
    have hφ1' : 𝔯.phi π N x i ≤ 1 := hφ1
    have hφ0' : 0 ≤ 𝔯.phi π N x i := hφ0
    have htw : 𝔯.tower.ny (N + i) (𝔯.tw π N x i) =
        lamW α N (N + i) * 𝔯.phi π N x i * 𝔯.tower.ny N (𝔯.b N) := by
      rw [tw, 𝔯.tower.ny_smul, 𝔯.tower.ny_Jpow, cf, ite_eq_left hi, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam i) hφ0')]
    rw [htw, abs_of_nonneg (mul_nonneg (hω _).le (mul_nonneg (mul_nonneg (hlam i) hφ0') hb)),
      abs_of_nonneg (mul_nonneg hb (mul_nonneg (hlam i) (hω _).le))]
    calc ω (N + i) * (lamW α N (N + i) * 𝔯.phi π N x i * 𝔯.tower.ny N (𝔯.b N))
        ≤ ω (N + i) * (lamW α N (N + i) * 1 * 𝔯.tower.ny N (𝔯.b N)) := by
          gcongr
          · exact (hω _).le
          · exact hlam i
      _ = 𝔯.tower.ny N (𝔯.b N) * (lamW α N (N + i) * ω (N + i)) := by ring
  rw [hsplit]
  have n1 := norm_sub_le (A + B + (S - 1) • 𝔈.ι N (𝔯.b N)) D
  have n2 := norm_add_le (A + B) ((S - 1) • 𝔈.ι N (𝔯.b N))
  have n3 := norm_add_le A B
  linarith

end AtomicGroupRecurrence
end TransitiveOperators

#print axioms TransitiveOperators.AtomicGroupRecurrence.norm_ι_F_sub_le
