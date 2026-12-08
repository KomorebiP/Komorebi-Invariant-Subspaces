import KomorebiAtomicSignedStages

/-! Assemble the weighted stage certificate using the signed grid at every
successor. The inductive indexing adapts Lin's Apache-2.0
SeqSpace/Construction.lean at the pinned revision. -/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

structure SignedWeights (p : ℝ≥0∞) (α ω : ℕ → ℝ) : Prop where
  finite_p : p ≠ ⊤
  α_pos : ∀ n, 0 < α n
  α_lt_one : ∀ n, α n < 1
  ω_pos : ∀ n, 0 < ω n

namespace SignedWeights

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (hK : SignedWeights p α ω)

/-- The step chosen at a stage (`exists_seqStepOut`). -/
def nextOut {m : ℕ} (st : SignedStage p m) : SignedStepOut p α ω st :=
  Classical.choice (exists_signed_step_out hK.finite_p α ω hK.α_pos hK.α_lt_one hK.ω_pos st)

/-- The stages of the recursion. -/
def stages (m : ℕ) : SignedStage p m :=
  Nat.rec (motive := fun m => SignedStage p m) (SignedStage.zero p) (fun _ st => (hK.nextOut p st).nx)
    m

/-- The steps of the recursion. -/
def outs (m : ℕ) : SignedStepOut p α ω (hK.stages p m) :=
  hK.nextOut p (hK.stages p m)

theorem stages_succ (m : ℕ) : hK.stages p (m + 1) = (hK.outs p m).nx := rfl

/-- The tower of the recursion. -/
abbrev tower : SeqTower p α ω where
  E m := FinLp p (Fin (hK.stages p m).d)
  M m := PiLp p (fun _ : Fin (hK.outs p m).m => FinLp p (Fin (hK.stages p m).d))
  ny m z := ‖(hK.stages p m).G z‖
  ny_zero_eq _ := rfl
  α_pos := hK.α_pos
  α_lt_one := hK.α_lt_one
  ω_pos := hK.ω_pos
  step m := (hK.outs p m).S

/-- The target of group `N`. -/
def b (N : ℕ) : (hK.tower p).E N := (hK.stages p N).tgt (Fin.last N)

/-- The maps of group `N` on level `N + K`. -/
def F (N K : ℕ) (z : (hK.tower p).E (N + K)) : (hK.tower p).E (N + K) :=
  (hK.stages p (N + K)).P ⟨N, by omega⟩ z z

theorem F_zero (N : ℕ) (z : (hK.tower p).E (N + 0)) : hK.F p N 0 z = 0 := by
  show (hK.stages p N).P (Fin.last N) z z = 0
  rw [(hK.stages p N).P_last]
  rfl

/-! ### Initial-segment coordinates -/

theorem le_d (m : ℕ) : m + 1 ≤ (hK.stages p m).d := by
  induction m with
  | zero => exact (SignedStage.zero p).one_le_d
  | succ m ih => exact (Nat.succ_le_succ ih).trans (hK.outs p m).d_lt

/-- The tower is in initial-segment coordinates (the levels are `ℓ^p(Fin d)` themselves). -/
def initCoords : InitCoords p (hK.tower p).J where
  d m := (hK.stages p m).d
  d_le m := (hK.outs p m).d_lt.le
  d_tendsto := tendsto_atTop_mono (hK.le_d p) (tendsto_add_atTop_nat 1)
  e _ := LinearIsometryEquiv.refl ℂ _
  e_J m x := (hK.outs p m).S_J x



theorem rmin_le_radius {i k : ℕ} (h : i < k) :
    (hK.stages p k).rmin ≤ (hK.stages p i).radius := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [stages_succ, (hK.outs p i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    rw [stages_succ, (hK.outs p k).rmin_eq]
    exact (min_le_left _ _).trans ih

def zeroStages : ZeroMiddleStages (hK.tower p) where
  op n := (hK.stages p n).T
  order n := (hK.stages p n).d
  movement n := stageScale (n + 1) * min (hK.stages p n).rmin (hK.stages p n).radius
  radius n := (hK.stages p n).radius
  norm_op n := (hK.stages p n).norm_T_le.trans (by
    have : 0 ≤ stageScale n := by unfold stageScale; positivity
    linarith)
  ny_op n z := ((hK.stages p n).ny_T_le z).trans (by
    have : 0 ≤ stageScale n := by unfold stageScale; positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 - stageScale n ≤ 1 by linarith)
      (norm_nonneg ((hK.stages p n).G z)))
  order_pos n := (hK.stages p n).one_le_d
  nilpotent_at_order n := (hK.stages p n).nilpotent
  inc n := (hK.outs p n).inc
  inc_ny n := (hK.outs p n).inc_ny
  radius_le_one n := (hK.stages p n).radius_spec.2.1
  budget i n hin := by
    change stageScale (n + 1) * min (hK.stages p n).rmin (hK.stages p n).radius ≤
      (hK.stages p i).radius * stageScale (n + 1)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by unfold stageScale; positivity)
    rcases hin.lt_or_eq with hi | rfl
    · exact (min_le_left _ _).trans (hK.rmin_le_radius p hi)
    · exact min_le_right _ _
  power_budget n := (hK.stages p n).radius_spec.2.2.1

theorem dense_eq (n K i : ℕ) :
    (hK.stages p (n + K)).dense ⟨n, by omega⟩ i =
      Jpow (hK.tower p).J n K ((hK.stages p n).dense (Fin.last n) i) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (n + K)).nx.dense (Fin.castSucc ⟨n, by omega⟩) i = _
    rw [(hK.outs p (n + K)).dense_succ, ih]
    rfl

theorem tgt_eq (N K : ℕ) :
    (hK.stages p (N + K)).tgt ⟨N, by omega⟩ = Jpow (hK.tower p).J N K (hK.b p N) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (N + K)).nx.tgt (Fin.castSucc ⟨N, by omega⟩) = _
    rw [(hK.outs p (N + K)).tgt_succ, ih]
    rfl

theorem rd_eq (N K : ℕ) (z : FinLp p (Fin (hK.stages p (N + K)).d)) :
    (hK.stages p (N + K)).rd ⟨N, by omega⟩ z = (hK.tower p).ny N ((hK.tower p).down N K z) := by
  induction K with
  | zero =>
    change (hK.stages p N).rd (Fin.last N) z = _
    rw [(hK.stages p N).rd_last]
    rfl
  | succ K ih => exact ((hK.outs p (N + K)).rd_succ ⟨N, by omega⟩ z).trans (ih _)

/-- The new terms of the steps are the new terms of the groups. -/
theorem signedStepH_eq (N K : ℕ) (z : (hK.tower p).E (N + K + 1)) :
    signedStepH α (hK.stages p (N + K)) (hK.outs p (N + K)).S ⟨N, by omega⟩ z =
      (hK.tower p).grpH (hK.b p) N K z := by
  unfold signedStepH SeqTower.grpH
  rw [hK.tgt_eq p N K, hK.rd_eq p N K]
  by_cases hKN : K ≤ N
  · rw [ite_eq_left (show N + K ≤ 2 * N by omega), ite_eq_left hKN]
    rfl
  · rw [ite_eq_right (show ¬ N + K ≤ 2 * N by omega), ite_eq_right hKN]
    rfl

/-! ### The fields of the record -/



/-- (ispseq-rec) for the groups. -/
theorem approx (N K : ℕ) (z : (hK.tower p).E (N + K + 1))
    (hz : ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1) :
    ‖hK.F p N (K + 1) z - ((hK.tower p).step (N + K)).dmap (hK.F p N K) z -
      (hK.tower p).grpH (hK.b p) N K z‖ ≤ (1 / 2) ^ (N + K + 1) := by
  rw [← hK.signedStepH_eq p N K z]
  exact (hK.outs p (N + K)).approx ⟨N, by omega⟩ z (hz.trans (by push_cast; linarith))

/-- (ispseq-diff) for the groups. -/
theorem diff : (hK.tower p).DiffIneq (hK.b p) (fun n => (1 / 2) ^ n) (hK.F p) := by
  intro N K z z'
  rw [← hK.signedStepH_eq p N K z, ← hK.signedStepH_eq p N K z']
  exact (hK.outs p (N + K)).diff ⟨N, by omega⟩ z z'

/-- The auxiliary bound of group `N` on level `N + K`. -/
def pbd (N K : ℕ) : ℝ := (hK.stages p (N + K)).Pbd ⟨N, by omega⟩

/-- After the active steps the auxiliary bounds of a group grow by a summable amount. -/
theorem pbd_le (N j : ℕ) : hK.pbd p N (N + 1 + j) ≤ hK.pbd p N (N + 1) + (1 - (1 / 2) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : hK.pbd p N (N + 1 + j + 1) ≤
        hK.pbd p N (N + 1 + j) + (1 / 2) ^ (N + (N + 1 + j) + 1) :=
      (hK.outs p (N + (N + 1 + j))).Pbd_le ⟨N, by omega⟩ (show 2 * N < N + (N + 1 + j) by omega)
    have h2 : ((1 : ℝ) / 2) ^ (N + (N + 1 + j) + 1) ≤ (1 / 2) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by ring
    rw [show N + 1 + (j + 1) = N + 1 + j + 1 by omega, pow_succ]
    linarith

/-- A uniform bound for the auxiliary bounds of a group. -/
theorem pbd_le_sum (N K : ℕ) :
    hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1 := by
  have hlow : ∀ K, K ≤ N + 1 → hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| :=
    fun K hKN => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |hK.pbd p N j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  rcases le_or_gt K (N + 1) with hKN | hKN
  · linarith [hlow K hKN]
  · obtain ⟨j, rfl⟩ : ∃ j, K = N + 1 + j := ⟨K - (N + 1), by omega⟩
    have := hK.pbd_le p N j
    have := hlow (N + 1) le_rfl
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    linarith



def dense (n : ℕ) : ℕ → (hK.tower p).E n := (hK.stages p n).dense (Fin.last n)

private theorem target_at_add
    {tower : SeqTower p α ω} (u : ∀ n, ℕ → tower.E n) (n K i : ℕ)
    (hs : seqSched (n + K) = (n, i)) :
    scheduledTargets u (n + K) = Jpow tower.J n K (u n i) := by
  rw [scheduledTargets, hs]
  change (if h : n ≤ n + K then
    Nat.add_sub_of_le h ▸ Jpow tower.J n (n + K - n) (u n i) else 0) = _
  rw [dif_pos (Nat.le_add_right n K)]
  have hcast (j : ℕ) (hj : j = K) (heq : n + j = n + K) :
      (heq ▸ Jpow tower.J n j (u n i)) = Jpow tower.J n K (u n i) := by
    subst j
    rfl
  exact hcast _ (Nat.add_sub_cancel_left n K) _

theorem scheduled_eq (m : ℕ) : hK.b p m = scheduledTargets (hK.dense p) m := by
  generalize hs : seqSched m = s
  obtain ⟨q, i⟩ := s
  have hqm : q ≤ m := by simpa [hs] using seqSched_fst_le m
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hqm
  rw [target_at_add p (hK.dense p) q K i hs]
  change (hK.stages p (q + K)).tgt (Fin.last (q + K)) = _
  rw [(hK.stages p (q + K)).tgt_last]
  simpa only [hs, dense] using hK.dense_eq p q K i

def allFields (N m : ℕ) :
    let V := FinLp p (Fin (hK.stages p m).d)
    V → (V →L[ℂ] V) :=
  if h : N ≤ m then (hK.stages p m).P ⟨N, by omega⟩ else fun _ => 0

theorem allFields_orderTwo (N m : ℕ) (z : (hK.tower p).E m) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧
      hK.allFields p N m z = aeval ((hK.zeroStages p).op m) f := by
  by_cases h : N ≤ m
  · simp only [allFields, dite_eq_left h]
    exact ((hK.stages p m).P_field _).mem z
  · simp only [allFields, dite_eq_right h]
    exact ⟨0, by simp, by simp, by simp⟩

theorem allFields_auxiliary_bound (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m z y, (hK.tower p).ny m (hK.allFields p N m z y) ≤ B * (hK.tower p).ny m y := by
  let B : ℝ := (∑ j ∈ Finset.range (N + 2), |hK.pbd p N j|) + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, fun m z y => ?_⟩
  by_cases hNm : N ≤ m
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNm
    simp only [allFields, dite_eq_left (Nat.le_add_right N K)]
    exact ((hK.stages p (N + K)).P_ny ⟨N, by omega⟩ z y).trans
      (mul_le_mul_of_nonneg_right (hK.pbd_le_sum p N K) (norm_nonneg _))
  · simp only [allFields, dite_eq_right hNm, zero_apply, map_zero, norm_zero]
    exact mul_nonneg hB (norm_nonneg _)

theorem allFields_group (N K : ℕ) (z : (hK.tower p).E (N + K)) :
    hK.allFields p N (N + K) z z = hK.F p N K z := by
  simp only [allFields, F, dite_eq_left (Nat.le_add_right N K)]

/-- The full signed-grid stage certificate. Every successor uses
exists_weighted_signed_coupling and the checked order-two field constructions. -/
def certificate : WeightedStageCertificate p α ω where
  tower := hK.tower p
  coordinates := hK.initCoords p
  stages := hK.zeroStages p
  denseSeq := hK.dense p
  denseRange n := (hK.stages p n).dense_last
  field := hK.allFields p
  orderTwo := hK.allFields_orderTwo p
  fieldBound := hK.allFields_auxiliary_bound p
  cost n := (hK.stages p n).cost
  hasCost n := (hK.stages p n).hasCost
  coefficientBudget n := (hK.stages p n).radius_spec.2.2.2
  error n := (1 / 2) ^ n
  errorSummable := summable_geometric_of_norm_lt_one (by norm_num)
  errorNonneg n := by positivity
  start N z := by
    simpa only [Nat.add_zero] using (hK.allFields_group p N 0 z).trans (hK.F_zero p N z)
  step N K z hz := by
    have hnext : hK.allFields p N (N + K + 1) z z = hK.F p N (K + 1) z := by
      simpa only [Nat.add_succ] using hK.allFields_group p N (K + 1) z
    rw [← funext (hK.scheduled_eq p), hnext]
    have hf : (fun y => hK.allFields p N (N + K) y y) = hK.F p N K := by
      funext y
      exact hK.allFields_group p N K y
    rw [hf]
    exact hK.approx p N K z hz
  diff := by
    have hf : (fun N K z => hK.allFields p N (N + K) z z) = hK.F p := by
      funext N K z
      exact hK.allFields_group p N K z
    change (hK.tower p).DiffIneq (scheduledTargets (hK.dense p)) _ _
    rw [hf, ← funext (hK.scheduled_eq p)]
    exact hK.diff p

end SignedWeights

section EllThree

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The signed weighted construction closes on complex counting-measure ℓ³. -/
theorem exists_signed_ellThree :
    ∃ T : SeqLp 3 →L[ℂ] SeqLp 3, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  have h : SignedWeights 3 lpAlpha lpOmega :=
    ⟨by norm_num, lpAlpha_pos, lpAlpha_lt_one, fun _ => by norm_num [lpOmega]⟩
  exact (h.certificate 3).onEllThree

end EllThree

/-- The signed weighted grid gives a transitive quasinilpotent contraction
on each complex counting-measure ℓᵖ with finite p ≥ 1. -/
theorem exists_signed_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T : SeqLp p →L[ℂ] SeqLp p, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  rcases (Fact.out : 1 ≤ p).eq_or_lt with hp₁ | hp₁
  · subst p
    have h : SignedWeights 1 l1Alpha l1Omega :=
      ⟨ENNReal.one_ne_top, l1Alpha_pos, l1Alpha_lt_one, l1Omega_pos⟩
    exact (h.certificate 1).onEllOne
  · have h : SignedWeights p lpAlpha lpOmega :=
      ⟨hp, lpAlpha_pos, lpAlpha_lt_one, fun _ => by norm_num [lpOmega]⟩
    exact (h.certificate p).onSeqLp (seqWeights_lp p hp₁ hp) hp

/-- The same conclusion expressed in terms of norm-dense polynomial orbits. -/
theorem exists_signed_seqLp_dense_polynomial_orbits (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T : SeqLp p →L[ℂ] SeqLp p, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      ∀ x : SeqLp p, x ≠ 0 → Dense (Set.range fun q : ℂ[X] => aeval T q x) := by
  obtain ⟨T, hT, hnil, hcyc⟩ := exists_signed_seqLp p hp
  exact ⟨T, hT, hnil, fun x hx => hcyc.dense_aeval hx⟩

end KomorebiAtomic

#print axioms KomorebiAtomic.SignedWeights.certificate
#print axioms KomorebiAtomic.exists_signed_ellThree
#print axioms KomorebiAtomic.exists_signed_seqLp
#print axioms KomorebiAtomic.exists_signed_seqLp_dense_polynomial_orbits

