module
public import Endpoint
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Separation
open Descent
abbrev Seq := ℕ → ℂ
abbrev Inputs := Seq × Seq
abbrev Mat := ℕ → ℕ → ℂ
def head (v : Seq) (n : ℕ) (i : Fin n) := v i.val

def box (M : ℝ) : Set Seq := Set.univ.pi (fun _ => closedBall 0 M)

def visible (s : Finset ℕ) (b : ℝ) : Set Seq :=
  ⋃ i ∈ s, {x : Seq | b ≤ ‖x i‖}

def admissible (s t : Finset ℕ) (b M : ℝ) : Set Inputs :=
  ((box M ∩ visible s b) ×ˢ (box M ∩ visible t b)) ∩
    ⋂ n : ℕ, {z | matching (head z.1 n) (head z.2 n) ≤ M}

theorem visible_closed (s : Finset ℕ) (b : ℝ) : IsClosed (visible s b) :=
  isClosed_biUnion_finset fun i _ => isClosed_le continuous_const (continuous_apply i).norm

theorem bounded_cost (n : ℕ) (M : ℝ) :
    IsClosed {z : Inputs | matching (head z.1 n) (head z.2 n) ≤ M} := by
  let f := fun (σ : Equiv.Perm (Fin n)) (z : Inputs) =>
    ∑ i : Fin n, ‖z.1 i.val‖ * ‖z.2 (σ i).val‖
  have h : {z : Inputs | matching (head z.1 n) (head z.2 n) ≤ M} =
      ⋂ σ, {z | f σ z ≤ M} := by
    ext z
    rw [Set.mem_iInter]
    constructor
    · intro hz σ; exact (bound _ _ σ).trans hz
    · intro hz
      obtain ⟨σ,hs⟩ := best (head z.1 n) (head z.2 n)
      exact hs.le.trans (hz σ)
  rw [h]
  exact isClosed_iInter fun σ => isClosed_le (by unfold f;fun_prop) continuous_const

theorem compact (s t : Finset ℕ) (b M : ℝ) :
    IsCompact (admissible s t b M) := by
  have h : IsCompact (box M) := isCompact_univ_pi (fun i => isCompact_closedBall _ _)
  exact ((h.inter_right (visible_closed s b)).prod
    (h.inter_right (visible_closed t b))).inter_right (isClosed_iInter (fun n => bounded_cost n M))

def sectionMat (A : Mat) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i.val j.val

def form (A : Mat) (n : ℕ) (z : Inputs) :=
  ∑ i, (sectionMat A n).mulVec (head z.1 n) i * head z.2 n i

theorem form_continuous (A : Mat) (n : ℕ) : Continuous (form A n) := by
  unfold form
  simp only [Matrix.mulVec,dotProduct,head]
  fun_prop

/-- Matrix tail deleted when only its first n rows and columns are kept. -/
def tail (A : Mat) (n i j : ℕ) := if i < n ∧ j < n then 0 else A i j

structure Approximable (A : Mat) where
  err : ℕ → ℝ
  pos : ∀ n, 0 ≤ err n
  vanishes : Tendsto err atTop (𝓝 0)
  rows : ∀ n m i, ∑ j, ‖sectionMat (tail A n) m i j‖ ≤ err n
  cols : ∀ n m j, ∑ i, ‖sectionMat (tail A n) m i j‖ ≤ err n

theorem expand (A : Mat) (n : ℕ) (z : Inputs) :
    form A n z = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, A i j * z.1 j * z.2 i := by
  have h := Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range n, A i j * z.1 j * z.2 i) n
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (∑ j : Fin n, A i.val j.val * z.1 j.val) * z.2 i.val = _
  rw [Finset.sum_mul]
  exact Fin.sum_univ_eq_sum_range (fun j => A i.val j * z.1 j * z.2 i.val) n

theorem difference (A : Mat) {n m : ℕ} (hn : n ≤ m) (z : Inputs) :
    form A m z - form A n z = form (tail A n) m z := by
  rw [sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add,expand,expand,expand]
  have f (i j : ℕ) : A i j * z.1 j * z.2 i - tail A n i j * z.1 j * z.2 i =
      if i < n ∧ j < n then A i j * z.1 j * z.2 i else 0 := by
    unfold tail
    split <;> simp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,f]
  symm
  let w := fun i j => if i < n ∧ j < n then A i j * z.1 j * z.2 i else 0
  calc
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i j :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        (ite_eq_left ⟨Finset.mem_range.mp hi,Finset.mem_range.mp hj⟩).symm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, w i j := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_subset (Finset.range_mono hn) ?_)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h.2))
    _ = _ := by
      refine Finset.sum_subset (Finset.range_mono hn) ?_
      intro i _ hi
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (fun h => hi (Finset.mem_range.mpr h.1)))

variable {A : Mat} {s t : Finset ℕ} {b M : ℝ}

/-- A pairing defined through increasing finite sections. -/
def value (A : Mat) (z : Inputs) := limUnder atTop (fun n => form A n z)

theorem cauchy_bound (h : Approximable A) {z : Inputs} (hz : z ∈ admissible s t b M)
    {n m : ℕ} (hn : n ≤ m) : dist (form A m z) (form A n z) ≤ h.err n * M := by
  have le : matching (head z.1 m) (head z.2 m) ≤ M := Set.mem_iInter.mp hz.2 m
  rw [dist_eq_norm,difference A hn]
  exact (Endpoint.test (sectionMat (tail A n) m) (head z.1 m) (head z.2 m)
    (h.pos n) (h.rows n m) (h.cols n m)).trans (mul_le_mul_of_nonneg_left le (h.pos n))

theorem converges (h : Approximable A) {z : Inputs} (hz : z ∈ admissible s t b M) :
    Tendsto (fun n => form A n z) atTop (𝓝 (value A z)) := by
  have hc : CauchySeq (fun n => form A n z) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have lim : Tendsto (fun n => h.err n * M) atTop (𝓝 0) := by
      simpa using h.vanishes.mul_const M
    obtain ⟨n,hn⟩ := (lim.eventually_lt_const hε).exists
    exact ⟨n,fun m hm => lt_of_le_of_lt (cauchy_bound h hz hm) hn⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  unfold value
  rw [hv.limUnder_eq]
  exact hv

theorem continuous_value (h : Approximable A) : ContinuousOn (value A) (admissible s t b M) := by
  have cv : TendstoUniformlyOn (form A) (value A) atTop (admissible s t b M) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have lim : Tendsto (fun n => h.err n * M) atTop (𝓝 0) := by
      simpa using h.vanishes.mul_const M
    filter_upwards [lim.eventually_lt_const hε] with n hn z hz
    apply lt_of_le_of_lt _ hn
    apply le_of_tendsto ((converges h hz).dist (tendsto_const_nhds (x := form A n z)))
    filter_upwards [eventually_ge_atTop n] with m hm using cauchy_bound h hz hm
  exact cv.continuousOn (Frequently.of_forall fun n => (form_continuous A n).continuousOn)

/-- Compact separation for any prescribed class of good polynomials.
For example, membership of a polynomial may require divisibility by
X^d and endpoint operator norm at most one. -/
theorem finite_tests (A : ℂ[X] → Mat) (good : Set ℂ[X])
    (hA : ∀ q ∈ good, Nonempty (Approximable (A q)))
    (point : ∀ z ∈ admissible s t b M, ∃ q ∈ good, 0 < (value (A q) z).re) :
    ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧ (∀ q ∈ test, q ∈ good) ∧
      ∀ z ∈ admissible s t b M, ∃ q ∈ test, μ ≤ (value (A q) z).re := by
  classical
  let K := admissible s t b M
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact s t b M)
  let U : (good × {r : ℝ // 0 < r}) → Set K :=
    fun i => {z | i.2.val < (value (A i.1.val) z.val).re}
  have ho (i) : IsOpen (U i) := by
    obtain ⟨h⟩ := hA _ i.1.property
    have cont : Continuous (fun z : K => value (A i.1.val) z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (continuous_value h)
    exact isOpen_lt continuous_const (Complex.continuous_re.comp cont)
  have cover : (Set.univ : Set K) ⊆ ⋃ i, U i := by
    intro z _
    obtain ⟨q,hq,hp⟩ := point z.val z.property
    exact Set.mem_iUnion.mpr ⟨(⟨q,hq⟩,⟨_,half_pos hp⟩),half_lt_self hp⟩
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover U ho cover
  have low : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ f, r ≤ i.2.val := by
    rcases f.eq_empty_or_nonempty with h | h
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image f (fun j => j.2.val) h
    exact ⟨i.2.val,i.2.property,hi⟩
  obtain ⟨μ,hμ,hlo⟩ := low
  refine ⟨f.image (fun i => i.1.val),μ,hμ,?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact i.1.property
  · intro z hz
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp (hf (Set.mem_univ (⟨z,hz⟩ : K)))
    obtain ⟨hi,hh⟩ := Set.mem_iUnion.mp h
    exact ⟨i.1.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,(hlo _ hi).trans (le_of_lt hh)⟩
end Separation
end TQ
end
