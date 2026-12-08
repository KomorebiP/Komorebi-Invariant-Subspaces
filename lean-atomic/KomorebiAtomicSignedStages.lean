import KomorebiAtomicStageFields
import KomorebiAtomicSignedCoupling
import KomorebiAtomicSeqLp

/-! Weighted finite stages from the signed successor. Stage bookkeeping
adapts Lin's Apache-2.0 SeqSpace/ConstructionStep.lean at the pinned revision. -/

noncomputable section

open Polynomial Module Filter Topology
open scoped ENNReal NNReal

namespace KomorebiAtomic

open TransitiveOperators

structure SignedStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) where
  /-- the number of coordinates of level `m` -/
  d : ℕ
  one_le_d : 1 ≤ d
  /-- the auxiliary coordinates: `‖z‖_Y = ‖G z‖` -/
  G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)
  /-- the nilpotent of level `m` -/
  T : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)
  nilpotent : T ^ d = 0
  seed : FinLp p (Fin d)
  basis : Module.Basis (Fin d) ℂ (FinLp p (Fin d))
  basis_eq : ∀ i, basis i = (T ^ i.val) seed
  norm_T_le : ‖T‖ ≤ 1 - stageScale m
  ny_T_le : ∀ z, ‖G (T z)‖ ≤ (1 - stageScale m) * ‖G z‖
  /-- the dense sequences of the levels `n ≤ m`, pushed to level `m` -/
  dense : Fin (m + 1) → ℕ → FinLp p (Fin d)
  dense_last : DenseRange (dense (Fin.last m))
  /-- the targets of the groups `N ≤ m`, pushed to level `m` -/
  tgt : Fin (m + 1) → FinLp p (Fin d)
  tgt_last : tgt (Fin.last m) =
    dense ⟨(seqSched m).1, Nat.lt_succ_of_le (seqSched_fst_le m)⟩ (seqSched m).2
  /-- the readings of the groups `N ≤ m` -/
  rd : Fin (m + 1) → FinLp p (Fin d) → ℝ
  rd_last : rd (Fin.last m) = fun z => ‖G z‖
  rd_lip : ∀ N, ∃ C : ℝ, ∀ u u', |rd N u - rd N u'| ≤ C * ‖G (u - u')‖
  rd_zero : ∀ N, rd N 0 = 0
  /-- the multiplier fields of the groups `N ≤ m` -/
  P : Fin (m + 1) → FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))
  P_last : P (Fin.last m) = fun _ => 0
  P_field : ∀ N, OrderTwoField T (P N)
  /-- auxiliary bounds of the multiplier fields -/
  Pbd : Fin (m + 1) → ℝ
  Pbd_nonneg : ∀ N, 0 ≤ Pbd N
  P_ny : ∀ N z y, ‖G (P N z y)‖ ≤ Pbd N * ‖G y‖
  Pbd_last : Pbd (Fin.last m) = 0
  /-- `min (1, r i : i < m)` -/
  rmin : ℝ
  rmin_pos : 0 < rmin
  rmin_le_one : rmin ≤ 1


/-- Level `0`: one coordinate, `G = 1`, `T = 0`, no groups but the empty group `0`. -/
def SignedStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : SignedStage p 0 where
  d := 1
  one_le_d := le_rfl
  G := ContinuousLinearEquiv.refl ℂ _
  T := 0
  nilpotent := by simp
  seed := PiLp.single p 0 1
  basis := PiLp.basisFun p ℂ (Fin 1)
  basis_eq := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    simp [one_apply_eq_self]
  norm_T_le := by rw [norm_zero]; norm_num [stageScale]
  ny_T_le z := by
    simp only [zero_apply, map_zero, norm_zero]
    exact mul_nonneg (by norm_num [stageScale]) (norm_nonneg _)
  dense _ := TopologicalSpace.denseSeq (FinLp p (Fin 1))
  dense_last := TopologicalSpace.denseRange_denseSeq _
  tgt _ := TopologicalSpace.denseSeq (FinLp p (Fin 1)) (seqSched 0).2
  tgt_last := rfl
  rd _ z := ‖(ContinuousLinearEquiv.refl ℂ (FinLp p (Fin 1))) z‖
  rd_last := rfl
  rd_lip _ := ⟨1, fun u u' => by simpa using abs_norm_sub_norm_le u u'⟩
  rd_zero _ := by simp
  P _ _ := 0
  P_last := rfl
  P_field _ := OrderTwoField.zero _
  Pbd _ := 0
  Pbd_nonneg _ := le_rfl
  P_ny _ _ _ := by simp
  Pbd_last := rfl
  rmin := 1
  rmin_pos := one_pos
  rmin_le_one := le_rfl


variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section succ

variable {n : ℕ} (st : SignedStage p n) {a w : ℝ} {d' : ℕ}
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}
  (S : SeqStep p a w (FinLp p (Fin st.d)) M (FinLp p (Fin d'))
    (fun z => ‖st.G z‖) (fun z => ‖G' z‖))

/-- The dense sequences of the next stage: those of the old levels pushed by `S`, and
`denseSeq` for the new level. -/
def SignedStage.succDense : Fin (n + 1 + 1) → ℕ → FinLp p (Fin d') := fun n =>
  Fin.lastCases (motive := fun _ => ℕ → FinLp p (Fin d'))
    (TopologicalSpace.denseSeq (FinLp p (Fin d'))) (fun n i => S.Jlin (st.dense n i)) n

/-- The readings of the next stage: those of the old groups, read on the last slot, and
`‖G' ·‖` for the new group. -/
def SignedStage.succRd : Fin (n + 1 + 1) → FinLp p (Fin d') → ℝ := fun N =>
  Fin.lastCases (motive := fun _ => FinLp p (Fin d') → ℝ) (fun z => ‖G' z‖)
    (fun N z => st.rd N (S.lst z)) N

/-- The readings of the next stage are Lipschitz in the auxiliary norm, since
`(1 - a)^{1/p} ‖lst z‖_Y ≤ ‖z‖_Y`. -/
theorem SignedStage.succRd_lip (ha1 : a < 1) (N : Fin (n + 1 + 1)) :
    ∃ C : ℝ, ∀ u u', |st.succRd S N u - st.succRd S N u'| ≤ C * ‖G' (u - u')‖ := by
  cases N using Fin.lastCases with
  | last =>
    refine ⟨1, fun u u' => ?_⟩
    simp only [SignedStage.succRd, Fin.lastCases_last, one_mul, map_sub]
    exact abs_norm_sub_norm_le _ _
  | cast N =>
    obtain ⟨C, hC⟩ := st.rd_lip N
    have hpw : 0 < pw p (1 - a) := pw_pos p (by linarith)
    refine ⟨max C 0 / pw p (1 - a), fun u u' => ?_⟩
    simp only [SignedStage.succRd, Fin.lastCases_castSucc]
    have h1 := S.pw_mul_ny_lst_le_of_ny (u - u')
    beta_reduce at h1
    rw [S.lst_sub] at h1
    have h2 : ‖st.G (S.lst u - S.lst u')‖ ≤ ‖G' (u - u')‖ / pw p (1 - a) := by
      rw [le_div_iff₀ hpw]
      linarith
    calc |st.rd N (S.lst u) - st.rd N (S.lst u')| ≤ C * ‖st.G (S.lst u - S.lst u')‖ := hC _ _
      _ ≤ max C 0 * ‖st.G (S.lst u - S.lst u')‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max C 0 * (‖G' (u - u')‖ / pw p (1 - a)) :=
        mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max C 0 / pw p (1 - a) * ‖G' (u - u')‖ := by ring

/-- The next stage (step 9 of `exists_seqStepOut`), from the new level `d'` with auxiliary
coordinates `G'`, the new nilpotent `T'`, the fields `Q N` of the old groups with their
auxiliary bounds `Qbd N`, the new `rmin`. The new group `n + 1` gets
`denseSeq`, its scheduled target, the reading `‖G' ·‖` and the field `0`. -/
def SignedStage.succ (ha1 : a < 1) (hd' : 1 ≤ d') {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    (hT' : T' ^ d' = 0) (e : FinLp p (Fin d'))
    (b : Module.Basis (Fin d') ℂ (FinLp p (Fin d')))
    (hb : ∀ i, b i = (T' ^ i.val) e) (hT'norm : ‖T'‖ ≤ 1 - stageScale (n + 1))
    (hT'ny : ∀ z, ‖G' (T' z)‖ ≤ (1 - stageScale (n + 1)) * ‖G' z‖)
    (Q : Fin (n + 1) → FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')))
    (hQ : ∀ N, OrderTwoField T' (Q N)) (Qbd : Fin (n + 1) → ℝ) (hQbd₀ : ∀ N, 0 ≤ Qbd N)
    (hQbd : ∀ N z y, ‖G' (Q N z y)‖ ≤ Qbd N * ‖G' y‖) (rmin : ℝ) (hrmin : 0 < rmin)
    (hrmin1 : rmin ≤ 1) : SignedStage p (n + 1) where
  d := d'
  one_le_d := hd'
  G := G'
  T := T'
  nilpotent := hT'
  seed := e
  basis := b
  basis_eq := hb
  norm_T_le := hT'norm
  ny_T_le := hT'ny
  dense := st.succDense S
  dense_last := by
    simp only [SignedStage.succDense, Fin.lastCases_last]
    exact TopologicalSpace.denseRange_denseSeq _
  tgt N := Fin.lastCases (motive := fun _ => FinLp p (Fin d'))
    (st.succDense S ⟨(seqSched (n + 1)).1, Nat.lt_succ_of_le (seqSched_fst_le (n + 1))⟩
      (seqSched (n + 1)).2) (fun N => S.Jlin (st.tgt N)) N
  tgt_last := by simp only [Fin.lastCases_last]
  rd := st.succRd S
  rd_last := by simp only [SignedStage.succRd, Fin.lastCases_last]
  rd_lip := st.succRd_lip S ha1
  rd_zero N := by
    cases N using Fin.lastCases with
    | last => simp [SignedStage.succRd]
    | cast N => simp only [SignedStage.succRd, Fin.lastCases_castSucc, S.lst_zero, st.rd_zero]
  P N := Fin.lastCases
    (motive := fun _ => FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')))
    (fun _ => 0) Q N
  P_last := by simp only [Fin.lastCases_last]
  P_field N := by
    cases N using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact OrderTwoField.zero T'
    | cast N =>
      simp only [Fin.lastCases_castSucc]
      exact hQ N
  Pbd N := Fin.lastCases (motive := fun _ => ℝ) 0 Qbd N
  Pbd_nonneg N := by
    cases N using Fin.lastCases with
    | last => simp
    | cast N => simpa using hQbd₀ N
  P_ny N z y := by
    cases N using Fin.lastCases with
    | last => simp
    | cast N =>
      simp only [Fin.lastCases_castSucc]
      exact hQbd N z y
  Pbd_last := by simp only [Fin.lastCases_last]
  rmin := rmin
  rmin_pos := hrmin
  rmin_le_one := hrmin1

end succ

/-- Compactly supported new targets are injected during the active half of
each group. This is the finite stage version of SeqTower.grpH. -/
def signedStepH (α : ℕ → ℝ) {n : ℕ} (st : SignedStage p n) {a w : ℝ}
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {ny' : F → ℝ}
    (S : SeqStep p a w (FinLp p (Fin st.d)) M F (fun z => ‖st.G z‖) ny')
    (N : Fin (n + 1)) (z : F) : F :=
  if n ≤ 2 * (N : ℕ) then
    ((lamW α N n * cutoff (st.rd N (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 (st.tgt N)
  else 0

/-- Stage-local polynomial cost with respect to the auxiliary norm. -/
def LocalCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E ≃L[ℂ] E) (T : E →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ f : ℂ[X], ∀ B : ℝ, 0 ≤ B → f.coeff 0 = 0 → f.coeff 1 = 0 →
    (∀ y, ‖G (aeval T f y)‖ ≤ B * ‖G y‖) →
    ∃ q : ℂ[X], q.coeff 0 = 0 ∧ q.coeff 1 = 0 ∧ aeval T q = aeval T f ∧
      lipConst q 1 ≤ C * B

theorem SignedStage.exists_cost {n : ℕ} (st : SignedStage p n) :
    ∃ C, 0 ≤ C ∧ LocalCost st.G st.T C := by
  obtain ⟨C, hC, hrep⟩ := exists_orderTwo_coefficient_budget st.T st.nilpotent
  let U := ‖st.G.symm.toContinuousLinearMap‖
  let V := ‖st.G.toContinuousLinearMap‖
  have hU : 0 ≤ U := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  refine ⟨C * U * V, by positivity, fun f B hB hf0 hf1 haux => ?_⟩
  obtain ⟨q, hq0, hq1, heq, hq⟩ := hrep f hf0 hf1
  have hn : ‖aeval st.T f‖ ≤ U * B * V := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    calc
      _ ≤ U * ‖st.G (aeval st.T f y)‖ := StepAn.norm_le_cle_symm st.G _
      _ ≤ U * (B * ‖st.G y‖) := mul_le_mul_of_nonneg_left (haux y) hU
      _ ≤ U * (B * (V * ‖y‖)) := by
        gcongr
        exact StepAn.norm_cle_le st.G y
      _ = _ := by ring
  exact ⟨q, hq0, hq1, heq,
    hq.trans ((mul_le_mul_of_nonneg_left hn hC).trans_eq (by ring))⟩

def SignedStage.cost {n : ℕ} (st : SignedStage p n) : ℝ :=
  Classical.choose st.exists_cost

theorem SignedStage.cost_nonneg {n : ℕ} (st : SignedStage p n) : 0 ≤ st.cost :=
  (Classical.choose_spec st.exists_cost).1

theorem SignedStage.hasCost {n : ℕ} (st : SignedStage p n) : LocalCost st.G st.T st.cost :=
  (Classical.choose_spec st.exists_cost).2

def SignedStage.radius {n : ℕ} (st : SignedStage p n) : ℝ :=
  min 1 (min (stageScale n ^ st.d / (st.d + 1 : ℝ)) (stageScale n / (st.cost + 1)))

theorem SignedStage.radius_spec {n : ℕ} (st : SignedStage p n) :
    0 < st.radius ∧ st.radius ≤ 1 ∧
      (st.d : ℝ) * st.radius ≤ stageScale n ^ st.d ∧ st.cost * st.radius ≤ stageScale n := by
  have hs : 0 < stageScale n := by unfold stageScale; positivity
  have hd : 0 < (st.d : ℝ) + 1 := by positivity
  have hc : 0 < st.cost + 1 := by linarith [st.cost_nonneg]
  have hr : 0 < st.radius := lt_min zero_lt_one <|
    lt_min (div_pos (pow_pos hs _) hd) (div_pos hs hc)
  have hp := (le_div_iff₀ hd).mp
    (show st.radius ≤ stageScale n ^ st.d / (st.d + 1 : ℝ) from
      (min_le_right _ _).trans (min_le_left _ _))
  have hq := (le_div_iff₀ hc).mp
    (show st.radius ≤ stageScale n / (st.cost + 1) from
      (min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hr, min_le_left _ _, by nlinarith, by nlinarith⟩

/-- The exact finite laws used by the signed recurrence. -/
structure SignedStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) {n : ℕ}
    (st : SignedStage p n) where
  nx : SignedStage p (n + 1)
  m : ℕ
  S : SeqStep p (α n) (ω n) (FinLp p (Fin st.d))
    (PiLp p (fun _ : Fin m => FinLp p (Fin st.d))) (FinLp p (Fin nx.d))
    (fun z => ‖st.G z‖) (fun z => ‖nx.G z‖)
  S_J : ∀ x, S.Jlin x = zeroExt p x
  d_lt : st.d < nx.d
  inc : ‖nx.T - S.diag st.T 0 st.T‖ ≤ stageScale (n + 1) * min st.rmin st.radius
  inc_ny : ∀ z, ‖nx.G ((nx.T - S.diag st.T 0 st.T) z)‖ ≤
    (stageScale (n + 1) * min st.rmin st.radius) * ‖nx.G z‖
  rmin_eq : nx.rmin = min st.rmin st.radius
  dense_succ : ∀ N i, nx.dense N.castSucc i = S.Jlin (st.dense N i)
  tgt_succ : ∀ N, nx.tgt N.castSucc = S.Jlin (st.tgt N)
  rd_succ : ∀ N z, nx.rd N.castSucc z = st.rd N (S.lst z)
  approx : ∀ N (z : FinLp p (Fin nx.d)), ‖z‖ ≤ (n : ℝ) + 2 →
    ‖nx.P N.castSucc z z - S.dmap (fun y => st.P N y y) z - signedStepH α st S N z‖ ≤
      (1 / 2) ^ (n + 1)
  diff : ∀ N (z z' : FinLp p (Fin nx.d)),
    ‖nx.G (nx.P N.castSucc z z - nx.P N.castSucc z' z')‖ ≤
      ‖nx.G (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
        ‖nx.G (signedStepH α st S N z - signedStepH α st S N z')‖ +
          (1 / 2) ^ (n + 1) * ‖nx.G (z - z')‖
  Pbd_le : ∀ N : Fin (n + 1), 2 * (N : ℕ) < n → nx.Pbd N.castSucc ≤ st.Pbd N + (1 / 2) ^ (n + 1)

set_option maxHeartbeats 1400000 in
theorem exists_signed_step_out (hp : p ≠ ⊤) (α ω : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1) (hω : ∀ n, 0 < ω n)
    {n : ℕ} (st : SignedStage p n) : Nonempty (SignedStepOut p α ω st) := by
  classical
  have hd : 0 < st.d := st.one_le_d
  have hscale (m : ℕ) : 0 < stageScale m := by unfold stageScale; positivity
  have hhalf : stageScale n = 2 * stageScale (n + 1) := by unfold stageScale; rw [pow_succ]; ring
  have ht : ‖st.T‖ < 1 := st.norm_T_le.trans_lt (by linarith [hscale n])
  let δ := stageScale (n + 1) * min st.rmin st.radius
  have hδ : 0 < δ := mul_pos (hscale _) (lt_min st.rmin_pos st.radius_spec.1)
  have hδle : δ ≤ stageScale (n + 1) :=
    mul_le_of_le_one_right (hscale _).le ((min_le_left _ _).trans st.rmin_le_one)
  let ε := (1 / 2 : ℝ) ^ (n + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεsum : ε + ε = (1 / 2 : ℝ) ^ (n + 1) := by dsimp [ε]; ring
  obtain ⟨C, hC, hcomparisons⟩ :=
    exists_uniform_step_comparisons (p := p) (hα n) (hα₁ n) (hω n) st.G
  choose γ hγ hprovide using fun N : Fin (n + 1) =>
    exists_uniform_oldField (p := p) (w := ω n) (hα n) (hα₁ n) (st.P_field N)
      (st.Pbd_nonneg N) (st.P_ny N) hC ((n : ℝ) + 2) hε
  let η := Finset.univ.inf' Finset.univ_nonempty γ
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun N _ => hγ N
  have hηγ (N : Fin (n + 1)) : η ≤ γ N := Finset.inf'_le _ (Finset.mem_univ N)
  obtain ⟨o⟩ := exists_weighted_signed_coupling hp hd st.T ht st.seed st.basis st.basis_eq
    st.nilpotent (hα n) (hα₁ n) (hω n) st.G hδ hη
  let S := o.S
  obtain ⟨hG, hGi, hf, hl, htri⟩ := hcomparisons o.G' S
  choose Q hQ hQbd hQapp hQdiff using fun N : Fin (n + 1) =>
    hprovide N o.G' S hG hGi hf hl htri o.op o.lift (fun f g hf₀ hf₁ hg₀ hg₁ => by
      obtain ⟨h₁, h₂⟩ := o.split f g hf₀ hf₁ hg₀ hg₁
      exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (hηγ N) (by positivity))⟩)
  let j := st.d * st.d - 1
  have hj : j + 1 = st.d * st.d := by
    have := Nat.mul_pos hd hd
    dsimp [j]
    omega
  have hj₂ : 2 * j + 2 = 2 * (st.d * st.d) := by omega
  have hcyc : ∃ e, Submodule.span ℂ (Set.range fun k : ℕ => (o.op ^ k) e) = ⊤ := by
    refine ⟨o.seed, top_unique ?_⟩
    rw [← o.basis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, (o.basis_eq i).symm⟩
  have hfirst : ∀ z, S.fst z ≠ 0 → z ∉ LinearMap.range ((o.op ^ (j + 1)).toLinearMap) := by
    rw [hj]
    rintro z hz ⟨u, rfl⟩
    exact hz (o.first u)
  have hlast : ∀ v, S.tri 0 0 v ∈ LinearMap.range ((o.op ^ (2 * j + 2)).toLinearMap) := by
    rw [hj₂]
    exact o.last
  have hnew (N : Fin (n + 1)) :
      ∃ (Q' : FinLp p (Fin o.dim) → (FinLp p (Fin o.dim) →L[ℂ] FinLp p (Fin o.dim))) (B : ℝ),
        OrderTwoField o.op Q' ∧ 0 ≤ B ∧
        (∀ z y, ‖o.G' (Q' z y)‖ ≤ B * ‖o.G' y‖) ∧
        (2 * (N : ℕ) < n → B = 0) ∧
        (∀ z, ‖z‖ ≤ (n : ℝ) + 2 → ‖Q' z z - signedStepH α st S N z‖ ≤ ε) ∧
        ∀ z z', ‖o.G' (Q' z z - Q' z' z')‖ ≤
          ‖o.G' (signedStepH α st S N z - signedStepH α st S N z')‖ + ε * ‖o.G' (z - z')‖ := by
    by_cases hN : n ≤ 2 * (N : ℕ)
    · obtain ⟨D, hD⟩ := st.rd_lip N
      obtain ⟨Q', hQ', ⟨B, hB⟩, happ, hdiff⟩ :=
        exists_orderTwo_newField S (hα n) (hα₁ n) (hω n) j ⟨o.dim, o.nilpotent⟩
          hcyc hfirst hlast hD (st.rd_zero N) (lamW α N n) (st.tgt N) ((n : ℝ) + 2) hε
      refine ⟨Q', max B 0, hQ', le_max_right _ _, fun z y =>
        (hB z y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        fun h => (not_lt_of_ge hN h).elim, ?_, ?_⟩
      · simpa only [signedStepH, if_pos hN] using happ
      · simpa only [signedStepH, if_pos hN] using hdiff
    · refine ⟨fun _ => 0, 0, OrderTwoField.zero _, le_rfl, fun z y => by simp,
        fun _ => rfl, ?_, ?_⟩
      · intro z hz
        simpa [signedStepH, hN] using hε.le
      · intro z z'
        simpa [signedStepH, hN, map_sub] using mul_nonneg hε.le (norm_nonneg (o.G' (z - z')))
  choose Q' B hQ' hB0 hB hBoff hQ'app hQ'diff using hnew
  have hcap : 0 ≤ 1 - stageScale n := (norm_nonneg _).trans st.norm_T_le
  have hdiag : ‖S.diag st.T 0 st.T‖ ≤ 1 - stageScale n :=
    S.norm_diag_le_of_ny (hω n).le (fun _ => norm_nonneg _) hcap st.norm_T_le st.ny_T_le
      (by simpa only [norm_zero] using hcap)
  have hon : ‖o.op‖ ≤ 1 - stageScale (n + 1) := by
    have h := norm_sub_norm_le o.op (S.diag st.T 0 st.T)
    have he : ‖o.op - S.diag st.T 0 st.T‖ ≤ δ := o.near
    linarith
  have hony (z) : ‖o.G' (o.op z)‖ ≤ (1 - stageScale (n + 1)) * ‖o.G' z‖ := by
    have hh : ‖o.G' (S.diag st.T 0 st.T z)‖ ≤ (1 - stageScale n) * ‖o.G' z‖ :=
      S.ny_diag_le_of_ny (hα n).le (hα₁ n).le (fun _ => norm_nonneg _) hcap
        st.ny_T_le st.ny_T_le (by simpa only [norm_zero] using hcap) z
    have hsum : o.G' (o.op z) = o.G' ((o.op - S.diag st.T 0 st.T) z) + o.G' (S.diag st.T 0 st.T z) := by
      rw [← map_add, sub_apply, sub_add_cancel]
    rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add (o.near_aux z) hh).trans ?_)
    have hcoef : δ + (1 - stageScale n) ≤ 1 - stageScale (n + 1) := by linarith
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hdim : st.d < o.dim := by rw [o.dim_eq]; omega
  have hfield (N) : OrderTwoField o.op (fun z => Q N z + Q' N z) := (hQ N).add (hQ' N)
  have hny (N z y) : ‖o.G' ((Q N z + Q' N z) y)‖ ≤ (st.Pbd N + ε + B N) * ‖o.G' y‖ := by
    rw [add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hQbd N z y) (hB N z y))
  let nx := st.succ S (hα₁ n) (by omega : 1 ≤ o.dim) o.nilpotent o.seed o.basis o.basis_eq
    hon hony (fun N z => Q N z + Q' N z) hfield (fun N => st.Pbd N + ε + B N)
    (fun N => by have := st.Pbd_nonneg N; have := hB0 N; positivity) hny
    (min st.rmin st.radius) (lt_min st.rmin_pos st.radius_spec.1)
    ((min_le_left _ _).trans st.rmin_le_one)
  have hnxP (N z y) : nx.P N.castSucc z y = Q N z y + Q' N z y := by
    simp only [nx, SignedStage.succ, Fin.lastCases_castSucc]
    rfl
  refine ⟨{
    nx := nx
    m := o.m
    S := S
    S_J := o.initial
    d_lt := hdim
    inc := o.near
    inc_ny := o.near_aux
    rmin_eq := rfl
    dense_succ := fun N i => by
      simp only [nx, SignedStage.succ, SignedStage.succDense, Fin.lastCases_castSucc]
      rfl
    tgt_succ := fun N => by
      simp only [nx, SignedStage.succ, Fin.lastCases_castSucc]
      rfl
    rd_succ := fun N z => by
      simp only [nx, SignedStage.succ, SignedStage.succRd, Fin.lastCases_castSucc]
      rfl
    approx := ?_
    diff := ?_
    Pbd_le := ?_ }⟩
  · intro N z hz
    change FinLp p (Fin o.dim) at z
    let D := S.dmap (fun y => st.P N y y) z
    let H := signedStepH α st S N z
    calc
      _ = ‖Q N z z + Q' N z z - D - H‖ :=
        congrArg (fun x : FinLp p (Fin o.dim) => ‖x - D - H‖) (hnxP N z z)
      _ = ‖(Q N z z - D) + (Q' N z z - H)‖ := by congr 1; abel
      _ ≤ ε + ε := (norm_add_le _ _).trans (add_le_add (hQapp N z hz) (hQ'app N z hz))
      _ = _ := hεsum
  · intro N z z'
    change FinLp p (Fin o.dim) at z z'
    calc
      _ = ‖o.G' ((Q N z z + Q' N z z) - (Q N z' z' + Q' N z' z'))‖ :=
        congrArg (fun x : FinLp p (Fin o.dim) => ‖o.G' x‖)
          (congrArg₂ (fun x y : FinLp p (Fin o.dim) => x - y) (hnxP N z z) (hnxP N z' z'))
      _ = ‖o.G' (Q N z z - Q N z' z') + o.G' (Q' N z z - Q' N z' z')‖ := by
        rw [add_sub_add_comm, map_add]
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ((add_le_add (hQdiff N z z') (hQ'diff N z z')).trans ?_)
        change _ ≤ ‖o.G' (S.dmap (fun y => st.P N y y) z - S.dmap (fun y => st.P N y y) z')‖ +
          ‖o.G' (signedStepH α st S N z - signedStepH α st S N z')‖ +
          (1 / 2 : ℝ) ^ (n + 1) * ‖o.G' (z - z')‖
        rw [← hεsum]
        apply le_of_eq
        ring
  · intro N hN
    simp only [nx, SignedStage.succ, Fin.lastCases_castSucc, hBoff N hN, add_zero]
    linarith

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_signed_step_out

