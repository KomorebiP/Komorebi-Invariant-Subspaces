import TransitiveOperators.SeqSpace.RecordCyclic

/-! The zero-middle weighted tower needs only power budgets for quasinilpotence.
The compatible reference of a nilpotent stage is itself nilpotent at the same
order. The statements below use the pinned sequence-tower interface. -/

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

def stageScale (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

/-- A stage can meet its power and polynomial budgets at the same time. -/
theorem exists_stage_radii (d : ℕ → ℕ) (cost : ℕ → ℝ) (hc : ∀ n, 0 ≤ cost n) :
    ∃ r : ℕ → ℝ, ∀ n, 0 < r n ∧ r n ≤ 1 ∧
      (d n : ℝ) * r n ≤ stageScale n ^ d n ∧ cost n * r n ≤ stageScale n := by
  let r n := min 1 (min (stageScale n ^ d n / ((d n : ℝ) + 1))
    (stageScale n / (cost n + 1)))
  refine ⟨r, fun n => ?_⟩
  have hs : 0 < stageScale n := by unfold stageScale; positivity
  have hd : 0 < (d n : ℝ) + 1 := by positivity
  have hcost : 0 < cost n + 1 := by linarith [hc n]
  have hr : 0 < r n := lt_min zero_lt_one <| lt_min
    (div_pos (pow_pos hs _) hd) (div_pos hs hcost)
  have hp : r n * ((d n : ℝ) + 1) ≤ stageScale n ^ d n :=
    (le_div_iff₀ hd).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hq : r n * (cost n + 1) ≤ stageScale n :=
    (le_div_iff₀ hcost).mp ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hr, min_le_left _ _, by nlinarith, by nlinarith⟩

/-- At each finite step the list of previously issued radius requests is
finite, and they can all be respected with a strictly positive movement. -/
theorem exists_scheduled_movements (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ δ : ℕ → ℝ, (∀ m, 0 < δ m) ∧
      ∀ n m, n ≤ m → δ m ≤ r n * (1 / 2) ^ (m + 2) := by
  let active (m : ℕ) := Finset.range (m + 1)
  have hactive (m : ℕ) : (active m).Nonempty := Finset.nonempty_range_add_one
  let δ m := (active m).inf' (hactive m) r * (1 / 2) ^ (m + 2)
  refine ⟨δ, fun m => ?_, fun n m hnm => ?_⟩
  · exact mul_pos ((Finset.lt_inf'_iff _).2 fun n _ => hr n) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le r (Finset.mem_range.2 (by omega)))
      (by positivity)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ}

/-- The norm-limit data of the written zero-middle recurrence. `radius n` bounds
every later increment after removing its geometric factor. -/
structure ZeroMiddleStages (tower : SeqTower p α ω) where
  op : ∀ n, tower.E n →L[ℂ] tower.E n
  order : ℕ → ℕ
  movement : ℕ → ℝ
  radius : ℕ → ℝ
  norm_op : ∀ n, ‖op n‖ ≤ 1
  ny_op : ∀ n z, tower.ny n (op n z) ≤ tower.ny n z
  order_pos : ∀ n, 0 < order n
  nilpotent_at_order : ∀ n, op n ^ order n = 0
  inc : ∀ n, ‖op (n + 1) - (tower.step n).diag (op n) 0 (op n)‖ ≤ movement n
  inc_ny : ∀ n z,
    tower.ny (n + 1) ((op (n + 1) - (tower.step n).diag (op n) 0 (op n)) z) ≤
      movement n * tower.ny (n + 1) z
  radius_le_one : ∀ n, radius n ≤ 1
  budget : ∀ n m, n ≤ m → movement m ≤ radius n * (1 / 2) ^ (m + 2)
  power_budget : ∀ n, (order n : ℝ) * radius n ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ order n

namespace ZeroMiddleStages

variable {tower : SeqTower p α ω} (st : ZeroMiddleStages tower)

/-- Extend the stage by repeating it and using zero middle actions. -/
def reference (n : ℕ) : ∀ m, tower.E m →L[ℂ] tower.E m :=
  tower.iterDiag (fun _ => 0) n (st.op n)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable (embedding : TowerEmbedding tower.J X)

theorem exists_references [CompleteSpace X] :
    ∃ R : ℕ → X →L[ℂ] X, ∀ n, embedding.ExtendsOp n (st.reference n) (R n) := by
  choose R hR using fun n => embedding.exists_extendsOp
    (tower.isCompat_iterDiag (fun _ => 0) n (st.op n))
    (tower.norm_iterDiag_le (fun _ => 0) (st.op n) zero_le_one (st.norm_op n)
      (fun y => by simpa using st.ny_op n y) (by simp))
  exact ⟨R, hR⟩

variable {R : ℕ → X →L[ℂ] X} (hR : ∀ n, embedding.ExtendsOp n (st.reference n) (R n))
include hR

theorem norm_reference_le_one (n : ℕ) : ‖R n‖ ≤ 1 :=
  ExtendsOp.norm_le embedding (hR n)
    (tower.norm_iterDiag_le (fun _ => 0) (st.op n) zero_le_one (st.norm_op n)
      (fun y => by simpa using st.ny_op n y) (by simp))

theorem norm_reference_step (n : ℕ) : ‖R (n + 1) - R n‖ ≤ st.movement n := by
  have hstep : embedding.ExtendsOp (n + 1)
      (tower.iterDiag (fun _ => 0) (n + 1) ((tower.step n).diag (st.op n) 0 (st.op n))) (R n) :=
    ExtendsOp.congr embedding (ExtendsOp.mono embedding (hR n) (Nat.le_succ n))
      fun _ hm => tower.iterDiag_succ_base (fun _ => 0) (st.op n) hm
  have hdiff := ExtendsOp.sub embedding (hR (n + 1)) hstep
  have hmove : 0 ≤ st.movement n := (norm_nonneg _).trans (st.inc n)
  refine ExtendsOp.norm_le embedding hdiff fun m hm => ?_
  change ‖tower.iterDiag (fun _ => 0) (n + 1) (st.op (n + 1)) m -
    tower.iterDiag (fun _ => 0) (n + 1) ((tower.step n).diag (st.op n) 0 (st.op n)) m‖ ≤ _
  rw [tower.iterDiag_sub]
  exact tower.norm_iterDiag_le _ _ hmove (st.inc n) (st.inc_ny n)
    (fun _ _ => by simpa using hmove) m hm

theorem reference_pow_eq_zero (n : ℕ) : R n ^ st.order n = 0 := by
  have hlevel (m : ℕ) (hm : n ≤ m) : st.reference n m ^ st.order n = 0 := by
    induction m, hm using Nat.le_induction with
    | base => simpa only [reference, tower.iterDiag_self] using st.nilpotent_at_order n
    | succ m hm ih =>
      change tower.iterDiag (fun _ => 0) n (st.op n) (m + 1) ^ st.order n = 0
      change tower.iterDiag (fun _ => 0) n (st.op n) m ^ st.order n = 0 at ih
      rw [tower.iterDiag_succ _ _ hm, SeqStep.diag_pow, ih, zero_pow (st.order_pos n).ne']
      ext z
      simp [SeqStep.diag_apply, SeqStep.tri_zero]
  refine ExtendsOp.unique embedding (ExtendsOp.pow embedding (hR n) (st.order n)) ?_
  intro m hm z
  simp [hlevel m hm]

theorem exists_reference_limit [CompleteSpace X] :
    ∃ T : X →L[ℂ] X, Tendsto R atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧
      ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1) := by
  have hC : CauchySeq R := by
    refine cauchySeq_of_le_geometric_two (C := 1 / 2) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc
      _ ≤ st.movement n := st.norm_reference_step embedding hR n
      _ ≤ st.radius n * (1 / 2) ^ (n + 2) := st.budget n n le_rfl
      _ ≤ 1 * (1 / 2 : ℝ) ^ (n + 2) :=
        mul_le_mul_of_nonneg_right (st.radius_le_one n) (by positivity)
      _ = _ := by rw [one_div, inv_pow]; field_simp; ring
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨T, hT, le_of_tendsto (continuous_norm.tendsto T |>.comp hT)
    (Eventually.of_forall (st.norm_reference_le_one embedding hR)), fun n => ?_⟩
  have h := dist_le_of_forall_dist_succ_le hT (m := n) (c := st.radius n) fun k hk => by
    rw [dist_eq_norm, norm_sub_rev]
    exact (st.norm_reference_step embedding hR k).trans (st.budget n k hk)
  rwa [dist_eq_norm, norm_sub_rev] at h

/-- Nilpotent references and the prescribed movement give the fast power estimate. -/
theorem norm_pow_limit_le {T : X →L[ℂ] X} (hn : ‖T‖ ≤ 1)
    (htail : ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1)) (n : ℕ) :
    ‖T ^ st.order n‖ ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ st.order n := by
  have h := norm_pow_sub_pow_le hn (st.norm_reference_le_one embedding hR n) (st.order n)
  rw [st.reference_pow_eq_zero embedding hR n, sub_zero, one_pow, mul_one] at h
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ st.radius n := by
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (htail n)) hpos
  exact h.trans ((mul_le_mul_of_nonneg_left ((htail n).trans
    (by simpa using mul_le_mul_of_nonneg_left hhalf hr)) (Nat.cast_nonneg _)).trans (st.power_budget n))

/-- This proof of spectral radius zero uses the fast powers directly. -/
theorem spectralRadius_limit_eq_zero [CompleteSpace X] {T : X →L[ℂ] X} (hn : ‖T‖ ≤ 1)
    (htail : ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1)) :
    spectralRadius ℂ T = 0 := by
  apply le_antisymm _ bot_le
  rw [spectralRadius_eq_of_unital]
  apply iSup₂_le
  intro z hz
  have hz0 : z = 0 := by
    by_contra hne
    have hzpos := norm_pos_iff.mpr hne
    have hdec : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn'⟩ := (Metric.tendsto_atTop.mp hdec) ‖z‖ hzpos
    have hsmall : (1 / 2 : ℝ) ^ (n + 1) < ‖z‖ := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n + 1))]
        using hn' n le_rfl
    have hzp := spectrum.pow_mem_pow T (st.order n) hz
    have hle := (spectrum.norm_le_norm_of_mem hzp).trans
      (st.norm_pow_limit_le embedding hR hn htail n)
    rw [norm_pow] at hle
    have hroot := (pow_le_pow_iff_left₀ (norm_nonneg _)
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n + 1)) (st.order_pos n).ne').mp hle
    exact (not_lt_of_ge hroot) hsmall
  simp [hz0]

omit hR in
/-- Construct a quasinilpotent contraction from the zero-middle stages. -/
theorem exists_quasinilpotent_limit [CompleteSpace X] :
    ∃ (R : ℕ → X →L[ℂ] X) (T : X →L[ℂ] X),
      (∀ n, embedding.ExtendsOp n (st.reference n) (R n)) ∧
      Tendsto R atTop (𝓝 T) ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1) := by
  obtain ⟨R, hR⟩ := st.exists_references embedding
  obtain ⟨T, hT, hn, htail⟩ := st.exists_reference_limit embedding hR
  exact ⟨R, T, hR, hT, hn, st.spectralRadius_limit_eq_zero embedding hR hn htail, htail⟩

/-- A polynomial of a zero-middle reference acts on a truncation as its stage
polynomial and has a tail bound obtained from the auxiliary norm. -/
theorem orbit_distance_le {T : X →L[ℂ] X} (hn : ‖T‖ ≤ 1)
    (htail : ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1))
    (π : tower.Truncation embedding) (m : ℕ) (x : X) (q : ℂ[X])
    (hq0 : q.coeff 0 = 0) {B : ℝ} (hB : 0 ≤ B)
    (haux : ∀ y, tower.ny m (aeval (st.op m) q y) ≤ B * tower.ny m y) :
    Metric.infDist (embedding.ι m (aeval (st.op m) q (π.π m x))) (cyclicSubspace T x : Set X) ≤
      lipConst q 1 * (st.radius m * (1 / 2) ^ (m + 1)) * ‖x‖ +
      B * ‖x - embedding.ι m (π.π m x)‖ := by
  have hzero (k : ℕ) : aeval (0 : tower.M k →L[ℂ] tower.M k) q = 0 := by
    rw [← Polynomial.coeff_zero_eq_aeval_zero', hq0, map_zero]
  have hqR : embedding.ExtendsOp m (tower.iterDiag (fun _ => 0) m (aeval (st.op m) q))
      (aeval (R m) q) := by
    refine ExtendsOp.congr embedding (ExtendsOp.aeval embedding (hR m) q) fun k hk => ?_
    rw [reference, tower.aeval_iterDiag _ _ _ _ hk]
    congr 1
    exact funext fun j => (hzero j).symm
  have hhead : aeval (R m) q (embedding.ι m (π.π m x)) =
      embedding.ι m (aeval (st.op m) q (π.π m x)) := by
    rw [hqR m le_rfl, tower.iterDiag_self]
  have htailApply := π.norm_sub_π_le hqR hB haux (fun k hk => by simpa using hB) x
  have hqT : ‖aeval T q - aeval (R m) q‖ ≤ lipConst q 1 * (st.radius m * (1 / 2) ^ (m + 1)) :=
    (norm_aeval_sub_aeval_le q hn (st.norm_reference_le_one embedding hR m)).trans
      (mul_le_mul_of_nonneg_left (htail m) (lipConst_nonneg q zero_le_one))
  refine (Metric.infDist_le_dist_of_mem (aeval_mem_cyclicSubspace T x q)).trans ?_
  rw [dist_eq_norm]
  have hsplit : embedding.ι m (aeval (st.op m) q (π.π m x)) - aeval T q x =
      -((aeval T q - aeval (R m) q) x) - aeval (R m) q (x - embedding.ι m (π.π m x)) := by
    rw [map_sub, hhead, sub_apply]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ htailApply)
  rw [norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hqT (norm_nonneg x))

/-- Pass to the closed polynomial orbit with the group fixed. The only size
bounds are for the auxiliary norm and the coefficient-weighted radius. -/
theorem orbit_distance_tendsto {T : X →L[ℂ] X} (hn : ‖T‖ ≤ 1)
    (htail : ∀ n, ‖T - R n‖ ≤ st.radius n * (1 / 2) ^ (n + 1))
    (π : tower.Truncation embedding) (F : ∀ m, tower.E m → tower.E m) (x : X)
    {B : ℝ} (hB : 0 ≤ B) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0))
    (hwitness : ∀ᶠ m in atTop, ∃ q : ℂ[X], q.coeff 0 = 0 ∧
      aeval (st.op m) q (π.π m x) = F m (π.π m x) ∧
      (∀ y, tower.ny m (aeval (st.op m) q y) ≤ B * tower.ny m y) ∧
      lipConst q 1 * (st.radius m * (1 / 2) ^ (m + 1)) ≤ γ m) :
    Tendsto (fun m => Metric.infDist (embedding.ι m (F m (π.π m x)))
      (cyclicSubspace T x : Set X)) atTop (𝓝 0) := by
  have hx : Tendsto (fun m => ‖x - embedding.ι m (π.π m x)‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 (π.tendsto x)
  have hlim : Tendsto (fun m => γ m * ‖x‖ + B * ‖x - embedding.ι m (π.π m x)‖)
      atTop (𝓝 0) := by
    simpa using (hγ.mul_const ‖x‖).add (hx.const_mul B)
  refine squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg) ?_ hlim
  filter_upwards [hwitness] with m hm
  obtain ⟨q, hq0, hqF, haux, hpoly⟩ := hm
  rw [← hqF]
  exact (st.orbit_distance_le embedding hR hn htail π m x q hq0 hB haux).trans
    (add_le_add (mul_le_mul_of_nonneg_right hpoly (norm_nonneg x)) le_rfl)

end ZeroMiddleStages

/-- The terminal step of the weighted recurrence. First let a fixed group's
field values approach the closed orbit. Then revisit each fixed target at
arbitrarily late groups, whose target-distance errors tend to zero. -/
theorem isTransitive_of_recurrent_orbit_approximation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X)
    (target : ℕ → X) (F : ℕ → ℕ → X → X) {D : Set X} (hD : Dense D)
    (hrecur : ∀ y ∈ D, ∀ n, ∃ N ≥ n, target N = y)
    (horbit : ∀ N x, Tendsto (fun m => Metric.infDist (F N m x) (cyclicSubspace T x : Set X))
      atTop (𝓝 0))
    (happrox : ∀ x ≠ 0, ∀ y ∈ D, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, target N = y → ∀ᶠ m in atTop, ‖F N m x - y‖ ≤ e N) :
    IsTransitive T := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro x hx
  have hsub : D ⊆ (cyclicSubspace T x : Set X) := by
    intro y hy
    apply ((isClosed_cyclicSubspace T x).mem_iff_infDist_zero
      ⟨0, (cyclicSubspace T x).zero_mem⟩).2
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) Metric.infDist_nonneg
    obtain ⟨e, he, hnear⟩ := happrox x hx y hy
    have hsmall : ∀ᶠ N in atTop, e N < ε := he.eventually_lt_const hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hnear.and hsmall)
    obtain ⟨N, hN, ht⟩ := hrecur y hy n
    have hlim := (horbit N x).add_const (e N)
    have hdist : Metric.infDist y (cyclicSubspace T x : Set X) ≤ 0 + e N := by
      apply ge_of_tendsto hlim
      filter_upwards [(hn N hN).1 ht] with m hm
      refine Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl ?_)
      rw [dist_comm, dist_eq_norm]
      exact hm
    exact hdist.trans_lt (by simpa using (hn N hN).2)
  have hclosed := closure_minimal hsub (isClosed_cyclicSubspace T x)
  rw [hD.closure_eq] at hclosed
  exact eq_top_iff.2 fun y _ => hclosed (Set.mem_univ y)

/-- Assemble the limit and cyclicity from zero-middle stages, polynomial
witnesses with coefficient budgets, and recurrent target estimates. -/
theorem exists_transitive_quasinilpotent_of_weighted_fields
    {tower : SeqTower p α ω} (st : ZeroMiddleStages tower)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (embedding : TowerEmbedding tower.J X) (π : tower.Truncation embedding)
    (F : ∀ (_N m : ℕ), tower.E m → tower.E m) (target : ℕ → X) {D : Set X} (hD : Dense D)
    (hrecur : ∀ y ∈ D, ∀ n, ∃ N ≥ n, target N = y)
    (hfields : ∀ N, ∃ (B : ℝ) (γ : ℕ → ℝ), 0 ≤ B ∧ Tendsto γ atTop (𝓝 0) ∧
      ∀ x : X, ∀ᶠ m in atTop, ∃ q : ℂ[X],
      q.coeff 0 = 0 ∧ aeval (st.op m) q (π.π m x) = F N m (π.π m x) ∧
      (∀ y, tower.ny m (aeval (st.op m) q y) ≤ B * tower.ny m y) ∧
      lipConst q 1 * (st.radius m * (1 / 2) ^ (m + 1)) ≤ γ m)
    (happrox : ∀ x ≠ 0, ∀ y ∈ D, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ _N in atTop, target _N = y → ∀ᶠ m in atTop,
        ‖embedding.ι m (F _N m (π.π m x)) - y‖ ≤ e _N) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨R, T, hR, -, hn, hrad, htail⟩ := st.exists_quasinilpotent_limit embedding
  refine ⟨T, hn, hrad, isTransitive_of_recurrent_orbit_approximation T target
    (fun N m x => embedding.ι m (F N m (π.π m x))) hD hrecur ?_ happrox⟩
  intro N x
  obtain ⟨B, γ, hB, hγ, hN⟩ := hfields N
  exact st.orbit_distance_tendsto embedding hR hn htail π (F N) x hB hγ (hN x)

end KomorebiAtomic

#print axioms KomorebiAtomic.ZeroMiddleStages.exists_quasinilpotent_limit
#print axioms KomorebiAtomic.ZeroMiddleStages.orbit_distance_le
#print axioms KomorebiAtomic.ZeroMiddleStages.orbit_distance_tendsto
#print axioms KomorebiAtomic.isTransitive_of_recurrent_orbit_approximation
#print axioms KomorebiAtomic.exists_stage_radii
#print axioms KomorebiAtomic.exists_scheduled_movements
#print axioms KomorebiAtomic.exists_transitive_quasinilpotent_of_weighted_fields
