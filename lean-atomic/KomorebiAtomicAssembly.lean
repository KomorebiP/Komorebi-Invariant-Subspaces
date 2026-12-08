import KomorebiAtomicWeighted
import KomorebiAtomicTelescoping

/-! Weighted atomic assembly from the finite-stage laws. The proof promotes
the finite recurrence to dense orbits without assuming a group bound or an
infinite orbit condition. -/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ}
variable {tower : SeqTower p α ω}

private def extendTarget (m : ℕ) (s : ℕ × ℕ) (u : ∀ n, ℕ → tower.E n) : tower.E m :=
  if h : s.1 ≤ m then
    Nat.add_sub_of_le h ▸ Jpow tower.J s.1 (m - s.1) (u s.1 s.2)
  else 0

/-- The target at a stage is a member of a dense sequence from an already
built level, transported by the tower inclusions. -/
def scheduledTargets (u : ∀ n, ℕ → tower.E n) (m : ℕ) : tower.E m :=
  extendTarget m (seqSched m) u

theorem scheduledTargets_recur (u : ∀ n, ℕ → tower.E n) (hu : ∀ n, DenseRange (u n)) (n : ℕ) :
    ∃ D : Set (tower.E n), Dense D ∧ ∀ y ∈ D, ∀ n₀,
      ∃ K ≥ n₀, scheduledTargets u (n + K) = Jpow tower.J n K y := by
  refine ⟨Set.range (u n), hu n, ?_⟩
  rintro _ ⟨i, rfl⟩ n₀
  obtain ⟨N, hs, hN⟩ :=
    ((frequently_seqSched_eq n i).and_eventually (eventually_ge_atTop (n + n₀))).exists
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right n n₀).trans hN)
  refine ⟨K, by omega, ?_⟩
  rw [scheduledTargets, hs, extendTarget, dite_eq_left (Nat.le_add_right n K)]
  have hcast (j : ℕ) (hj : j = K) (heq : n + j = n + K) :
      (heq ▸ Jpow tower.J n j (u n i)) = Jpow tower.J n K (u n i) := by
    subst j
    rfl
  exact hcast (n + K - n) (by omega) _

/-- A compatible family of finite polynomial-action fields satisfying the
weighted one-step laws yields a transitive quasinilpotent contraction. -/
theorem exists_weighted_atomic_limit_of_stage_recurrence (st : ZeroMiddleStages tower)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (embedding : TowerEmbedding tower.J X) (π : tower.Truncation embedding)
    (hw : SeqWeights p α ω) (b : ∀ N, tower.E N)
    (P : ∀ (_N m : ℕ), tower.E m → (tower.E m →L[ℂ] tower.E m))
    (hP : ∀ N m z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ P N m z = aeval (st.op m) f)
    (hfield : ∀ N, ∃ B : ℝ, 0 ≤ B ∧ ∀ m z y, tower.ny m (P N m z y) ≤ B * tower.ny m y)
    (cost : ℕ → ℝ) (hcost : ∀ m, HasCoefficientCost m (st.op m) (cost m))
    (hbudget : ∀ m, cost m * st.radius m ≤ stageScale m)
    (ε : ℕ → ℝ) (hε : Summable ε) (hε₀ : ∀ n, 0 ≤ ε n)
    (hrecur : ∀ n, ∃ D : Set (tower.E n), Dense D ∧
      ∀ y ∈ D, ∀ n₀, ∃ K ≥ n₀, b (n + K) = Jpow tower.J n K y)
    (hstart : ∀ N z, P N N z z = 0)
    (hstep : ∀ N K (z : tower.E (N + K + 1)), ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1 →
      ‖P N (N + K + 1) z z - (tower.step (N + K)).dmap (fun y => P N (N + K) y y) z -
        tower.grpH b N K z‖ ≤ ε (N + K + 1))
    (hdiff : tower.DiffIneq b ε (fun N K z => P N (N + K) z z)) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  let grp : AtomicGroupRecurrence p α ω :=
    { tower := tower, ε := ε, ε_nonneg := hε₀, ρ := fun m => (m : ℝ) + 1,
      b := b, F := fun N K z => P N (N + K) z z, F_zero := hstart, approx := hstep, diff := hdiff }
  let err (n : ℕ) := ε (n + 1)
  have herr : Summable err := (summable_nat_add_iff 1).2 hε
  refine exists_weighted_atomic_limit st embedding π hw b P hP hfield cost hcost hbudget
    err herr (fun n => hε₀ (n + 1)) hrecur ?_
  intro N x S hsize hread htails
  filter_upwards [eventually_ge_atTop (N + (N + 1))] with m hm
  have hNm : N ≤ m := (Nat.le_add_right N (N + 1)).trans hm
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hNm
  have hK : N + 1 ≤ K := by omega
  have hρ (i : ℕ) : ‖x‖ ≤ grp.ρ (N + i + 1) := by
    change ‖x‖ ≤ ((N + i + 1 : ℕ) : ℝ) + 1
    push_cast
    linarith only [hsize, Nat.cast_nonneg (α := ℝ) i]
  have hfinite := grp.norm_ι_F_sub_le π N x hρ hread K hK
  have hsum : (∑ i ∈ Finset.range K, ε (N + i + 1)) ≤ ∑' i, err (N + i) :=
    Summable.sum_le_tsum _ (fun i _ => hε₀ _) (by
      simpa [Nat.add_comm, err] using (summable_nat_add_iff N).2 herr)
  have hbase : 0 ≤ 2 * pw p (kapW α N)⁻¹ * tower.ny N (b N) :=
    mul_nonneg (mul_nonneg zero_le_two (pw_nonneg p (inv_nonneg.2 (kapW_pos hw.α_pos hw.α_lt_one N).le)))
      (tower.ny_nonneg N (b N))
  have hbig : 0 ≤ (2 * pw p (kapW α N)⁻¹ * tower.ny N (b N) + ∑' i, err (N + i)) :=
    add_nonneg hbase (tsum_nonneg fun i => hε₀ _)
  have hmul : grp.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K ≤
      (2 * pw p (kapW α N)⁻¹ * tower.ny N (b N) + ∑' i, err (N + i)) * S :=
    mul_le_mul (add_le_add le_rfl hsum) (htails K) (norm_nonneg _) hbig
  exact hfinite.trans (by
    unfold weightedGroupError
    exact add_le_add (add_le_add (add_le_add hsum hmul) le_rfl) le_rfl)

end KomorebiAtomic

#print axioms KomorebiAtomic.exists_weighted_atomic_limit_of_stage_recurrence
#print axioms KomorebiAtomic.scheduledTargets_recur
