module
public import BridgeEstimate
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D A η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


def Supported (d : ℕ) (x : Blocks) := ∀ i, Inside d (x i)

theorem action_preserves {t : Op Space} (ht : ∀ x, Inside d (t x)) (P : Square H)
    {x : Blocks} (hx : Supported d x) :
    Supported d (action (substMatrix H t P) x) := by
  intro i
  rw [action]
  split
  · exact inside_sum _ fun j _ => inside_poly ht _ (hx _)
  · exact hx _

/-- Apply a finite matrix and set every position past the square to zero. -/
def finiteAct (A : BlockMatrix H) (x : Blocks) : Blocks :=
  fun i => if i ≤ H then action A x i else 0

theorem finite_at (A : BlockMatrix H) (x : Blocks) (i : Fin (H+1)) :
    finiteAct A x i.val = ∑ j : Fin (H+1), A i j (x j.val) := by
  rw [finiteAct,ite_eq_left (Nat.le_of_lt_succ i.isLt),action_at]

theorem finite_sup (A : BlockMatrix H) (K : Fin (H+1) → Fin (H+1) → ℝ)
    (ha : ∀ i j, ‖A i j‖ ≤ K i j) (hc : Both K C) (hp : 0 ≤ C)
    {x : Blocks} (hx : Sup x 1) : Sup (finiteAct A x) C := by
  intro i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change ‖finiteAct A x k.val‖ ≤ _
    rw [finite_at]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hc.1 k))
    intro j _
    exact ((A k j).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hx j.val)).trans (ha k j))
  · rw [finiteAct,ite_eq_right hi,norm_zero];exact hp

theorem finite_mass (A : BlockMatrix H) (K : Fin (H+1) → Fin (H+1) → ℝ)
    (ha : ∀ i j, ∀ y, Inside d y → size₁ d (A i j y) ≤ K i j * size₁ d y)
    (hc : Both K C) (hp : 0 ≤ C)
    {x : Blocks} (hx : Sum d x 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, size₁ d (finiteAct A x i) ≤ C := by
  have sub : ∑ i ∈ Finset.range n, size₁ d (finiteAct A x i) ≤
      ∑ i ∈ Finset.range (H+1+n), size₁ d (finiteAct A x i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => pos _ _)
  refine sub.trans ?_
  rw [Finset.sum_range_add,Finset.sum_eq_zero (s := Finset.range n)
    (fun i _ => by rw [finiteAct,ite_eq_right (by omega),size_zero]),add_zero,
    ← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i : Fin (H+1), ∑ j : Fin (H+1), K i j * size₁ d (x j.val) := by
      apply Finset.sum_le_sum
      intro i _
      rw [finite_at]
      exact (size_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ha i j _ (hx.1 _))
    _ ≤ ∑ j : Fin (H+1), C * size₁ d (x j.val) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc.2 j) (pos _ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j => size₁ d (x j))]
      exact mul_le_of_le_one_right hp (hx.2 _)

theorem finite_mul (A B : BlockMatrix H) (x : Blocks) :
    action A (finiteAct B x) = finiteAct (A*B) x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change action A (finiteAct B x) k.val = finiteAct (A*B) x k.val
    simp only [action_at,finite_at,map_sum,Matrix.mul_apply,sum_apply,mul_apply_eq_comp]
    rw [Finset.sum_comm]
  · simp [finiteAct,action,hi]

theorem finite_comp (A B : BlockMatrix H) (x : Blocks) :
    finiteAct A (action B x) = finiteAct (A*B) x := by
  funext i
  rw [finiteAct,finiteAct,action_mul]

def Small (d : ℕ) (F : Blocks → Blocks) (b : ℝ) :=
  ∀ x, (Sup x 1 → Sup (F x) b) ∧ (Sum d x 1 → Sum d (F x) b)

theorem Small.add {F G : Blocks → Blocks} {a b : ℝ}
    (hf : Small d F a) (hg : Small d G b) :
    Small d (fun x => F x + G x) (a+b) := by
  intro x
  exact ⟨fun hx => ((hf x).1 hx).add ((hg x).1 hx),
    fun hx => ((hf x).2 hx).add ((hg x).2 hx)⟩

theorem Small.neg {F : Blocks → Blocks} {b : ℝ} (hf : Small d F b) :
    Small d (fun x => - F x) b := by
  intro x
  constructor
  · intro hx i
    simp only [Pi.neg_apply,norm_neg]
    exact (hf x).1 hx i
  intro hx
  obtain ⟨h,g⟩ := (hf x).2 hx
  refine ⟨fun i j hj => by simp [h i j hj],?_⟩
  intro n
  simpa [size₁] using g n

theorem Small.scale {F : Blocks → Blocks} {b : ℝ} (hf : Small d F b) (z : ℂ) :
    Small d (fun x => z • F x) (‖z‖*b) := by
  intro x
  constructor
  · intro hx i
    simp only [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left ((hf x).1 hx i) (norm_nonneg _)
  intro hx
  obtain ⟨h,g⟩ := (hf x).2 hx
  refine ⟨fun i j hj => by simp [h i j hj],?_⟩
  intro n
  simp only [Pi.smul_apply,size_scale,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (g n) (norm_nonneg _)

theorem finite_polynomial {t : Op Space} (ht : ∀ x, Inside d (t x)) (P : Square H)
    (hP : Both (fun i j => joint d t (P i j)) C) (hp : 0 ≤ C) :
    Small d (finiteAct (substMatrix H t P)) C := by
  intro x
  have cost (i j) : ‖substMatrix H t P i j‖ ≤ joint d t (P i j) :=
    le_max_left _ _
  refine ⟨finite_sup _ _ cost hP hp,fun hx => ⟨?_,?_⟩⟩
  · intro i
    rw [finiteAct]
    split
    · exact action_preserves ht P hx.1 i
    · exact fun _ _ => rfl
  · exact finite_mass _ _ (fun i j y hy => poly_size ht (P i j) hy) hP hp hx

end Block
end Krylov
end TQ.Bands
end
