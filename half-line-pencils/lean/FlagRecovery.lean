module
public import NormalizedTests
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 900000
namespace MatchSpace
open Orbit

open Shift Separation
open scoped Polynomial
variable {x : Seq} {b M : ℝ} {s t : Finset ℕ}

def spike (i j : ℕ) := if j = i then (1:ℂ) else 0

theorem Rows.spike_eq (U : Rows) (i j : ℕ) :
    U.apply (spike j) i = U.A i j := by
  by_cases e : j < U.width i
  · simp [Rows.apply,spike,mul_ite,e]
  · simp [Rows.apply,spike,mul_ite,e,U.finite i j (by omega)]

theorem Rows.row_bound (U : Rows) (i n : ℕ) :
    ∑ j ∈ Finset.range n, ‖U.A i j‖ ≤ U.cap := by
  let m := n + i + 1
  let k : Fin m := ⟨i,by unfold m;omega⟩
  have h : (∑ j : Fin m, ‖U.A i j.val‖) ≤ U.cap := U.rows m k
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖U.A i j‖)] at h
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by unfold m;omega : n ≤ m)) (fun _ _ _ => norm_nonneg _)) h

/-- G undoes H. H and U use two bases with the same set of
retained coordinates I. Rows of J in I see only inputs from I. -/
structure Flag (U : Rows) (I : Set ℕ) where
  G : Rows
  H : Rows
  J : Rows
  undo : G.linear * H.linear = 1
  factor : H.linear = J.linear * U.linear
  support : ∀ i ∈ I, ∀ j ∉ I, J.A i j = 0

namespace Flag
variable {U : Rows} {I : Set ℕ}

open scoped Classical
def leakage (f : Flag U I) (i : ℕ) :=
  ∑ k ∈ (Finset.range (f.G.width i)).filter (· ∉ I), ‖f.G.A i k‖

theorem transfer (f : Flag U I) (i : ℕ) :
    ∃ (F : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ F, j ∈ I) ∧
      ∀ x : Seq, x i - (∑ j ∈ F, c j * U.apply x j) =
        ∑ k ∈ (Finset.range (f.G.width i)).filter (· ∉ I), f.G.A i k * f.H.apply x k := by
  classical
  let S := (Finset.range (f.G.width i)).filter (· ∈ I)
  let m := S.sup f.J.width
  let F := (Finset.range m).filter (· ∈ I)
  let c := fun j => ∑ k ∈ S, f.G.A i k * f.J.A k j
  refine ⟨F,c,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  intro x
  have he (k) (hk : k ∈ S) :
      ∑ j ∈ F, f.J.A k j * U.apply x j = f.H.apply x k := by
    have h : f.H.apply x k = f.J.apply (U.apply x) k := by
      change f.H.linear x k = (f.J.linear * U.linear) x k
      rw [f.factor]
    rw [h,f.J.eq _ k m (Finset.le_sup (f := f.J.width) hk)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj out
    rw [f.support k (Finset.mem_filter.mp hk).2 j
      (fun e => out (Finset.mem_filter.mpr ⟨hj,e⟩)),zero_mul]
  have ex : (∑ j ∈ F, c j * U.apply x j) = ∑ k ∈ S, f.G.A i k * f.H.apply x k := by
    simp only [c,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk => by rw [← Finset.mul_sum,he k hk]
  have all : ∑ k ∈ Finset.range (f.G.width i), f.G.A i k * f.H.apply x k = x i := by
    change (f.G.linear * f.H.linear) x i = x i
    rw [f.undo]
    rfl
  rw [ex,sub_eq_iff_eq_add,add_comm]
  exact all.symm.trans (Finset.sum_filter_add_sum_filter_not _ (· ∈ I) _).symm

theorem recover (f : Flag U I) (hM : 0 ≤ M)
    (small : ∀ i ∈ s, f.leakage i * f.H.cap * M < b) : Recovers U s I b M := by
  classical
  intro i hi
  obtain ⟨F,c,hF,hc⟩ := f.transfer i
  let n := i+1+F.sup U.width
  refine ⟨F,c,n,by unfold n;omega,fun j hj => ⟨hF j hj,?_⟩,?_⟩
  · exact (Finset.le_sup (f := U.width) hj).trans (Nat.le_add_left _ _)
  have delta (j : ℕ) :
      (if j = i then (1:ℂ) else 0) - (∑ k ∈ F, c k * U.A k j) =
      ∑ k ∈ (Finset.range (f.G.width i)).filter (· ∉ I), f.G.A i k * f.H.A k j := by
    simpa only [Rows.spike_eq,show spike j i = (if j = i then (1:ℂ) else 0) by
      simp [spike,eq_comm]] using hc (spike j)
  apply lt_of_le_of_lt _ (small i hi)
  apply mul_le_mul_of_nonneg_right _ hM
  simp_rw [delta]
  apply le_trans (Finset.sum_le_sum (fun j _ => norm_sum_le _ _))
  rw [Finset.sum_comm,leakage,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  simp only [norm_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (f.H.row_bound _ _) (norm_nonneg _)

theorem recover_half (f : Flag U I) (hM : 0 < M) (hb : 0 < b)
    (small : ∀ i ∈ s, f.leakage i * f.H.cap < b/(2*M)) : Recovers U s I b M := by
  apply f.recover hM.le
  intro i hi
  linarith [(lt_div_iff₀ (by positivity : 0 < 2*M)).mp (small i hi)]

end Flag

/-- The two tail estimates of (4.5) suffice once the triangular
factorizations and the change of basis are available. The cut L is
measured in coordinates. In the paper it is a multiple of p. -/
theorem separate_of_flags {p L : ℕ} {a l : ℕ → ℝ} {β : ℝ}
    (hp : 0 < p) (ha : Profile a) (hβ : 0 < β)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a β) (hM : 0 < M) (hb : 0 < b)
    (P U V : Rows) (hu : U.linear * P.linear = 1) (hV : ∀ i j, V.A i j = P.A j i)
    (front : Flag U (Set.Iio L)) (back : Flag V (Set.Ici (L+p)))
    (hf : ∀ i ∈ s, front.leakage i * front.H.cap < b/(2*M))
    (hg : ∀ j ∈ t, back.leakage j * back.H.cap < b/(2*M)) :
    ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧
      (∀ q ∈ test, Polynomial.X^p ∣ q ∧
        Contractive (Polynomial.aeval (model P U l p) q) ∧
        Endpoints (Polynomial.aeval (model P U l p) q)) ∧
      ∀ z ∈ admissible s t b M, ∃ q ∈ test,
        Summable (fun j => Polynomial.aeval (model P U l p) q z.1 j * z.2 j) ∧
        μ ≤ (bilinear (Polynomial.aeval (model P U l p) q z.1) z.2).re :=
  separate hp ha hβ hl e hM.le P U V hu hV (front.recover_half hM hb hf)
    (back.recover_half hM hb hg)

end MatchSpace
end TQ
end
