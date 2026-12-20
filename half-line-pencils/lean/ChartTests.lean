module
public import PowerTests
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


open Separation Descent Shift
variable {x y : Seq} {C M b : ℝ} {s t : Finset ℕ}

structure Rows where
  A : Mat
  cap : ℝ
  pos : 0 < cap
  width : ℕ → ℕ
  finite : ∀ i j, width i ≤ j → A i j = 0
  rows : ∀ n i, ∑ j, ‖sectionMat A n i j‖ ≤ cap
  cols : ∀ n j, ∑ i, ‖sectionMat A n i j‖ ≤ cap

def Rows.apply (U : Rows) (x : Seq) (i : ℕ) :=
  ∑ j ∈ Finset.range (U.width i), U.A i j * x j

theorem Rows.eq (U : Rows) (x : Seq) (i n) (hi : U.width i ≤ n) :
    U.apply x i = ∑ j ∈ Finset.range n, U.A i j * x j := by
  apply Finset.sum_subset (Finset.range_mono hi)
  intro j _ hj
  rw [U.finite i j (by simpa using hj),zero_mul]

theorem Rows.preserves (U : Rows) {w : Shift.Space} (h : Bound w x M) :
    Bound w (U.apply x) (U.cap*M) := by
  apply infinite_endpoint U.A U.pos U.rows U.cols h
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (U.width i)] with n hn
  exact U.eq x i n hn

theorem box_norm (hx : x ∈ box M) (i) : ‖x i‖ ≤ M := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using hx i (Set.mem_univ i)

theorem Rows.max_bound (U : Rows) (hx : x ∈ box M) (i) :
    ‖U.apply x i‖ ≤ U.cap * M := by
  let n := U.width i + i + 1
  let k : Fin n := ⟨i,by unfold n;omega⟩
  have hm := (norm_nonneg _).trans (box_norm hx i)
  rw [U.eq x i n (by unfold n;omega),← Fin.sum_univ_eq_sum_range (fun j => U.A i j * x j)]
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_right (U.rows n k) hm)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (box_norm hx _) (norm_nonneg _)

def Rows.out (U : Rows) (hx : x ∈ box M) : Shift.Space :=
  Shift.embed _ _ (U.max_bound hx)

theorem flip {w u : Shift.Space} (h : Bound w u M) : Bound u w M := by
  apply bound_sections.mpr
  intro n
  rw [symmetric]
  exact bound_sections.mp h n

/-- U acts on the input and V acts on the testing row. The two
transport estimates use opposite orientations of the pairing. -/
theorem paired_bound (U V : Rows) {z : Inputs} (hz : z ∈ admissible s t b M) :
    Bound (V.out hz.1.2.1) (U.apply z.1) (U.cap*(V.cap*M)) := by
  let x' := Shift.embed _ _ (box_norm hz.1.1.1)
  let y' := Shift.embed _ _ (box_norm hz.1.2.1)
  have e : Bound y' x' M := bound_sections.mpr (fun n => Set.mem_iInter.mp hz.2 n)
  have d : Bound x' (V.out hz.1.2.1) (V.cap*M) := V.preserves (flip e)
  exact U.preserves (flip d)


/-- Finite certificates for recovering each of the observed coordinates
using only positions in I. The coefficient identity is independent of x. -/
def Recovers (U : Rows) (s : Finset ℕ) (I : Set ℕ) (b M : ℝ) : Prop :=
  ∀ i ∈ s, ∃ (F : Finset ℕ) (a : ℕ → ℂ) (n : ℕ), i < n ∧
    (∀ k ∈ F, k ∈ I ∧ U.width k ≤ n) ∧
    (∑ j ∈ Finset.range n, ‖(if j = i then (1:ℂ) else 0) -
      ∑ k ∈ F, a k * U.A k j‖) * M < b

theorem Recovers.visible {U : Rows} {I : Set ℕ} (h : Recovers U s I b M)
    (hx : x ∈ box M) (hs : x ∈ visible s b) : ∃ k ∈ I, U.apply x k ≠ 0 := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
  obtain ⟨his,hib⟩ := Set.mem_iUnion.mp hi
  obtain ⟨F,a,n,hi,hf,err⟩ := h i his
  by_contra! vanish
  let f := fun j => (if j = i then (1:ℂ) else 0) - ∑ k ∈ F, a k * U.A k j
  have zero : ∑ j ∈ Finset.range n, (∑ k ∈ F, a k * U.A k j) * x j = 0 := by
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Finset.mul_sum,← U.eq x k n (hf k hk).2,vanish k (hf k hk).1,mul_zero]
  have eq : ∑ j ∈ Finset.range n, f j * x j = x i := by
    simp only [f,sub_mul,Finset.sum_sub_distrib,zero,sub_zero]
    simp [ite_mul,Finset.mem_range,hi]
  apply err.not_ge
  apply le_trans (show b ≤ ‖x i‖ from hib)
  rw [← eq]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (box_norm hx j) (norm_nonneg _)))


/-- Compact separation in the original coordinates, given the two
finite approximations from the change of basis. Each pair (n,c) denotes
the polynomial c X^n. U is the inverse change on vectors, V the transpose
of the forward change on rows. -/
theorem transported {l a : ℕ → ℝ} {β : ℝ} {p L : ℕ}
    (hp : 0 < p) (ha : Profile a) (hβ : 0 < β)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a β) (hM : 0 ≤ M)
    (U V : Rows) (front : Recovers U s (Set.Iio L) b M)
    (back : Recovers V t (Set.Ici (L+p)) b M)
    (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) :
    ∃ (test : Finset (ℕ × ℂ)) (μ : ℝ), 0 < μ ∧
      (∀ q ∈ test, p ≤ q.1 ∧ ‖q.2‖ * D q.1 ≤ 1) ∧
      ∀ z ∈ admissible s t b M, ∃ q ∈ test,
        μ ≤ (q.2 * response l p q.1 (U.apply z.1) (V.apply z.2)).re := by
  let K := admissible s t b M
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact s t b M)
  let X := fun z : K => U.apply z.val.1
  let Y := fun z : K => V.out z.property.1.2.1
  have hx (i) : Continuous (fun z : K => X z i) := by
    unfold X Rows.apply
    fun_prop
  have hy (i) : Continuous (fun z : K => Y z i) := by
    change Continuous (fun z : K => V.apply z.val.2 i)
    unfold Rows.apply
    fun_prop
  have gap (z : K) : ∃ i j, X z i ≠ 0 ∧ Y z j ≠ 0 ∧ i+p ≤ j := by
    obtain ⟨i,hi,ei⟩ := front.visible z.property.1.1.1 z.property.1.1.2
    obtain ⟨j,hj,ej⟩ := back.visible z.property.1.2.1 z.property.1.2.2
    exact ⟨i,j,ei,ej,(Nat.add_le_add_right (Set.mem_Iio.mp hi).le p).trans (Set.mem_Ici.mp hj)⟩
  have cost := mul_nonneg U.pos.le (mul_nonneg V.pos.le hM)
  obtain ⟨test,μ,hμ,ht,hz⟩ := finite_powers hp ha hβ hl e cost hx hy
    (fun z => paired_bound U V z.property) gap D hD
  exact ⟨test,μ,hμ,ht,fun z h => hz ⟨z,h⟩⟩

end MatchSpace
end TQ
end
