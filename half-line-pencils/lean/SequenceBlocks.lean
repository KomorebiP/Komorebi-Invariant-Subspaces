module
public import StageEstimates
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


def part (d : ℕ) (x : Seq) (j : ℕ) : Space :=
  embed (fun i => if i < d then x (j*d+i) else 0)
    (∑ i ∈ Finset.range d, ‖x (j*d+i)‖) fun i => by
    split
    · exact Finset.single_le_sum (fun k _ => norm_nonneg (x (j*d+k))) (Finset.mem_range.mpr ‹i < d›)
    · rw [norm_zero];exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem part_at (x : Seq) (j i d : ℕ) :
    part d x j i = if i < d then x (j*d+i) else 0 := rfl

def chunk (d : ℕ) : Seq →ₗ[ℂ] Blocks where
  toFun := part d
  map_add' := by
    intro x y
    funext j
    ext i
    simp [part_at,ite_add_ite]
  map_smul' := by
    intro z x
    funext j
    ext i
    simp [part_at,mul_ite]

theorem chunk_at (x : Seq) (j i d : ℕ) :
    chunk d x j i = if i < d then x (j*d+i) else 0 := rfl

theorem supported_chunk (d : ℕ) (x : Seq) : Supported d (chunk d x) :=
  fun _ _ h => ite_eq_right (not_lt_of_ge h)

def flat (d : ℕ) : Blocks →ₗ[ℂ] Seq where
  toFun := fun x i => x (i/d) (i%d)
  map_add' := by intro x y; rfl
  map_smul' := by intro z x; rfl

theorem flat_at (x : Blocks) (j : ℕ) {i : ℕ} (hi : i < d) :
    flat d x (j*d+i) = x j i := by
  change x ((j*d+i)/d) ((j*d+i)%d) = _
  rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

theorem flat_chunk (hd : 0 < d) (x : Seq) : flat d (chunk d x) = x := by
  funext i
  change chunk d x (i/d) (i%d) = _
  rw [chunk_at,ite_eq_left (Nat.mod_lt _ hd),Nat.mul_comm,Nat.div_add_mod]

theorem chunk_flat {x : Blocks} (h : Supported d x) : chunk d (flat d x) = x := by
  funext j
  ext i
  rw [chunk_at]
  split
  · exact flat_at x j ‹i < d›
  · exact (h j i (by omega)).symm

theorem group_sum {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n d : ℕ) :
    ∑ i ∈ Finset.range (n*d), f i =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range d, f (j*d+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem chunk_sup {x : Seq} (h : ∀ i, ‖x i‖ ≤ 1) (d : ℕ) : Sup (chunk d x) 1 := by
  intro j
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro i
  rw [chunk_at]
  split
  · exact h _
  · simp

theorem chunk_sum {x : Seq} (h : ∀ n, ∑ i ∈ Finset.range n, ‖x i‖ ≤ 1) (d : ℕ) :
    Sum d (chunk d x) 1 := by
  refine ⟨supported_chunk d x,fun n => ?_⟩
  refine le_trans ?_ (h (n*d))
  rw [group_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
    rw [chunk_at,ite_eq_left (Finset.mem_range.mp hi)])

theorem flat_sum (hd : 0 < d) {x : Blocks} (h : Sum d x M) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖flat d x i‖ ≤ M := by
  have le : n ≤ n*d := Nat.le_mul_of_pos_right n hd
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    (fun i _ _ => norm_nonneg _)).trans ?_
  rw [group_sum]
  refine le_trans ?_ (h.2 n)
  exact le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
    rw [flat_at x j (Finset.mem_range.mp hi)])

end Block
end Krylov
end TQ.Bands
end
