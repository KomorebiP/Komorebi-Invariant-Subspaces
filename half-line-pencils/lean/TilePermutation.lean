module
public import MeanProjection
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
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}


def permute {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Fin m → ℂ) (v : Space) : Space :=
  ∑ i, (c i * v (σ i).val) • atom i.val

theorem permute_at {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Fin m → ℂ) (v : Space) (i : Fin m) :
    permute σ c v i.val = c i * v (σ i).val := by
  change atRow i.val (permute σ c v) = _
  simp only [permute,map_sum,map_smul,smul_eq_mul,
    show ∀ j, atRow i.val (atom j) = spike j i.val from fun _ => rfl,spike,mul_ite]
  simp [Fin.val_inj]

theorem permute_in {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Fin m → ℂ) (v : Space) :
    Inside m (permute σ c v) := by
  intro i hi
  change atRow i (permute σ c v) = 0
  rw [permute,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  change _ • spike j.val i = 0
  rw [spike,ite_eq_right (by omega : i ≠ j.val),smul_zero]

theorem permute_norm {m : ℕ} (σ : Equiv.Perm (Fin m)) {c : Fin m → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (v : Space) : ‖permute σ c v‖ ≤ ‖v‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  by_cases hi : i < m
  · rw [permute_at σ c v ⟨i,hi⟩,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (v.norm_coe_le_norm _)
  rw [permute_in σ c v i (le_of_not_gt hi),norm_zero]
  exact norm_nonneg _

theorem permute_mass {m : ℕ} (σ : Equiv.Perm (Fin m)) {c : Fin m → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (v : Space) : size₁ m (permute σ c v) ≤ size₁ m v := by
  rw [size₁,size₁,← Fin.sum_univ_eq_sum_range (fun i => ‖v i‖),
    ← Fin.sum_univ_eq_sum_range (fun i => ‖permute σ c v i‖),
    ← Equiv.sum_comp σ (fun i : Fin m => ‖v i.val‖)]
  exact Finset.sum_le_sum fun i _ => by
    rw [permute_at,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc _)

theorem permute_add {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Fin m → ℂ) (v w : Space) :
    permute σ c (v+w) = permute σ c v + permute σ c w := by
  simp only [permute,BoundedContinuousFunction.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem permute_contract (X : Exact E) (x : E) (n : ℕ) (σ : Equiv.Perm (Fin (widthAt r p n)))
    {c : Fin (widthAt r p n) → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖X.inc (patch r p n (permute σ c (grid r p n (X.read x))))‖ ≤ ‖x‖ := by
  let z := patch r p n (permute σ c (grid r p n (X.read x)))
  have e : KBelow (fromOne (vec z)) (X.read x) 1 := by
    intro t ht a φ eq ε he
    let u := patch r p n (permute σ c (grid r p n (fromOne a)))
    let v := patch r p n (permute σ c (restricted r p n φ))
    refine ⟨vec u,form v,?_,?_⟩
    · have f : z = u+v := by
        unfold z
        rw [eq,grid_add,grid_row,permute_add,map_add]
      rw [f,← same_probe r p v]
      exact LinearMap.ext fun w => map_add (form w) (vec u) (vec v)
    · have hu : ‖vec u‖ ≤ ‖a‖ := by
        unfold u
        rw [vec_patch,realized_norm]
        exact (mul_le_mul_of_nonneg_left (permute_mass σ hc _) (rate_pos _).le).trans
          (grid_contraction r p n a)
      have hv : ‖form v‖ ≤ ‖φ‖ :=
        (form_patch r p n _).trans ((permute_norm σ hc _).trans (restricted_norm r p n φ))
      rw [one_mul]
      exact (add_le_add hu (mul_le_mul_of_nonneg_left hv ht.le)).trans (le_add_of_nonneg_right he.le)
  obtain ⟨y,hy,hu⟩ := X.mono x _ 1 zero_le_one e
  have eq := X.inj (hy.trans (X.core_eq z).symm)
  rw [eq,one_mul] at hu
  exact hu

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
