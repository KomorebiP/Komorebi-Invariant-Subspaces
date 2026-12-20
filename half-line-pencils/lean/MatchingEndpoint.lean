module
public import BlockAction
public import Separation
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


open Separation Descent

/-- Extend a prescribed finite injective list by swapping the next
output into place. No ordering of the matched samples is assumed. -/
theorem extend_prefix (σ : ℕ → ℕ) (hi : Function.Injective σ)
    (m n : ℕ) (hn : m ≤ n) (hs : ∀ j < m, σ j < n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, j.val < m → (τ j).val = σ j.val := by
  induction m with
  | zero => exact ⟨Equiv.refl _,fun i h => by omega⟩
  | succ m ih =>
    obtain ⟨τ,hτ⟩ := ih (by omega) (fun j hj => hs j (by omega))
    let i : Fin n := ⟨m,hn⟩
    let k : Fin n := ⟨σ m,hs m (by omega)⟩
    refine ⟨τ.trans (Equiv.swap (τ i) k),?_⟩
    intro j hj
    rw [Equiv.trans_apply]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h|h
    · have eq : j = i := Fin.ext h
      rw [eq,Equiv.swap_apply_left]
    have ne : τ j ≠ τ i := fun e => h.ne (congrArg Fin.val (τ.injective e))
    have ne' : τ j ≠ k := fun e => h.ne (hi ((hτ j h).symm.trans (congrArg Fin.val e)))
    rw [Equiv.swap_apply_of_ne_of_ne ne ne']
    exact hτ j h

variable {w : Shift.Space} {x y : ℕ → ℂ} {C M : ℝ}

theorem bound_sections :
    Bound w x M ↔ ∀ n, matching (head x n) (head w n) ≤ M := by
  classical
  constructor
  · intro h n
    obtain ⟨σ,e⟩ := best (head x n) (head w n)
    let ι := Equiv.ofInjective (fun i : Fin n => i.val) Fin.val_injective
    let τ := σ.extendDomain ι
    have he (i : Fin n) : τ i.val = (σ i).val := Equiv.Perm.extendDomain_apply_image σ ι i
    have t := h τ τ.injective n
    rw [← Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ * ‖w (τ j)‖)] at t
    rw [e]
    simpa only [he,head] using t
  · intro h σ hi m
    let n := m + (Finset.range m).sup σ + 1
    have hn : m ≤ n := by unfold n;omega
    have hs (j) (hj : j < m) : σ j < n := by
      have := Finset.le_sup (f := σ) (Finset.mem_range.mpr hj)
      unfold n
      omega
    obtain ⟨τ,hτ⟩ := extend_prefix σ hi m n hn hs
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ * ‖w (σ i)‖)]
    apply le_trans _ ((Descent.bound _ _ τ).trans (h n))
    apply Finset.sum_le_sum_of_injOn (fun i : Fin m => Fin.castLE hn i)
      (Fin.castLE_injective hn).injOn (Finset.subset_univ _)
    · intro i _
      simp only [head,hτ (Fin.castLE hn i) i.isLt,Fin.val_castLE,le_refl]
    · intro j _ _
      positivity

/-- Absolute row and column estimates act on the full matching space,
including inputs that need not be limits of finite sequences. -/
theorem infinite_endpoint (A : Mat) (hc : 0 < C)
    (hr : ∀ n i, ∑ j, ‖sectionMat A n i j‖ ≤ C)
    (hs : ∀ n j, ∑ i, ‖sectionMat A n i j‖ ≤ C)
    (h : Bound w x M)
    (hy : ∀ i, Tendsto (fun n => ∑ j ∈ Finset.range n, A i j * x j) atTop (𝓝 (y i))) :
    Bound w y (C*M) := by
  intro σ hi m
  have lim : Tendsto (fun n => ∑ i ∈ Finset.range m,
      ‖∑ j ∈ Finset.range n, A i j * x j‖ * ‖w (σ i)‖) atTop
      (𝓝 (∑ i ∈ Finset.range m, ‖y i‖ * ‖w (σ i)‖)) :=
    tendsto_finsetSum _ fun i _ => (hy i).norm.mul_const _
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (m + (Finset.range m).sup σ + 1)] with n hn
  have hm : m ≤ n := by omega
  have hσ (j) (hj : j < m) : σ j < n := by
    have := Finset.le_sup (f := σ) (Finset.mem_range.mpr hj)
    omega
  obtain ⟨τ,hτ⟩ := extend_prefix σ hi m n hm hσ
  have t := (Endpoint.endpoints (sectionMat A n) (head x n) (head w n) hc (hr n)
    (hs n)).trans (mul_le_mul_of_nonneg_left (bound_sections.mp h n) hc.le)
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    ‖∑ j ∈ Finset.range n, A i j * x j‖ * ‖w (σ i)‖)]
  apply le_trans _ ((Descent.bound _ _ τ).trans t)
  apply Finset.sum_le_sum_of_injOn (fun i : Fin m => Fin.castLE hm i)
    (Fin.castLE_injective hm).injOn (Finset.subset_univ _)
  · intro i _
    rw [← Fin.sum_univ_eq_sum_range (fun j => A i j * x j)]
    simp only [Matrix.mulVec,dotProduct,sectionMat,Matrix.of_apply,head,hτ (Fin.castLE hm i) i.isLt,Fin.val_castLE,le_refl]
  · intro j _ _
    positivity


def probe (w : Shift.Space) (n : ℕ) : Test w where
  len := n
  f i := if i < n then w i else 0
  cut _ hi := ite_eq_right (not_lt.mpr hi)
  allowed := ⟨id, Function.injective_id,fun i => by split <;> simp⟩

def convergent (w : Shift.Space) : Submodule ℂ (Ambient w) where
  carrier := {v | ∃ c, Tendsto (fun n => v (probe w n)) atTop (𝓝 c)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,ha.add hb⟩
  smul_mem' := by
    rintro z x ⟨a,ha⟩
    exact ⟨z • a,ha.const_smul z⟩

/-- Extend limits of finite row evaluations without any increase in norm. -/
theorem row_limit (w : Shift.Space) :
    ∃ φ : Ambient w →L[ℂ] ℂ, ‖φ‖ ≤ 1 ∧
    ∀ v : Ambient w, ∀ c, Tendsto (fun n => v (probe w n)) atTop (𝓝 c) → φ v = c := by
  let S := convergent w
  let lim := fun v : S => limUnder atTop (fun n => v.val (probe w n))
  have cv (v : S) : Tendsto (fun n => v.val (probe w n)) atTop (𝓝 (lim v)) := by
    obtain ⟨a,ha⟩ := v.property
    simpa only [lim,ha.limUnder_eq] using ha
  let f : S →ₗ[ℂ] ℂ := {
    toFun := lim
    map_add' := fun x y => tendsto_nhds_unique (cv (x+y)) ((cv x).add (cv y))
    map_smul' := fun z x => tendsto_nhds_unique (cv (z • x)) ((cv x).const_smul z) }
  have bound (v : S) : ‖f v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact le_of_tendsto (cv v).norm (Eventually.of_forall fun n => v.val.norm_coe_le_norm _)
  let g := f.mkContinuous 1 bound
  obtain ⟨φ,e,hφ⟩ := exists_extension_norm_eq S g
  refine ⟨φ,hφ.le.trans (g.opNorm_le_bound zero_le_one bound),?_⟩
  intro v a ha
  let u : S := ⟨v,a,ha⟩
  exact (e u).trans (tendsto_nhds_unique (cv u) ha)

/-- One continuous row represents the pairing on every input of finite
matching cost. Its value is an absolutely convergent sum. -/
theorem pairing (w : Shift.Space) :
    ∃ φ : Ambient w →L[ℂ] ℂ, ‖φ‖ ≤ 1 ∧ (∀ i, φ (unit w i) = w i) ∧
    ∀ {x M} (h : Bound w x M), Summable (fun i => ‖x i * w i‖) ∧
      φ (vector h) = ∑' i, x i * w i := by
  obtain ⟨φ,hφ,e⟩ := row_limit w
  refine ⟨φ,hφ,?_,?_⟩
  · intro i
    apply e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (ite_eq_left hn).symm
  · intro x M h
    have sm : Summable (fun i => ‖x i * w i‖) := by
      simp only [norm_mul]
      exact summable_of_sum_range_le (fun i => by positivity) (h id Function.injective_id)
    refine ⟨sm,e _ _ ?_⟩
    apply (Summable.of_norm sm).hasSum.tendsto_sum_nat.congr'
    filter_upwards with m
    rw [vector_apply,form]
    apply Finset.sum_congr (show Finset.range m = Finset.range (probe w m).len from rfl)
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    simp [probe,hi']

end MatchSpace
end TQ
end
