module
public import SequenceBlocks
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


/-- Control the two endpoint unit balls and the corresponding finite
absolute matrix sums, uniformly over all truncation orders. -/
def Balls (T : Module.End ℂ Seq) (b : ℝ) :=
  (∀ x : Seq, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖T x i‖ ≤ b) ∧
  (∀ x : Seq, (∀ n, ∑ i ∈ Finset.range n, ‖x i‖ ≤ 1) →
    ∀ n, ∑ i ∈ Finset.range n, ‖T x i‖ ≤ b)

def Schur (T : Module.End ℂ Seq) (b : ℝ) :=
  (∀ i n, ∑ j ∈ Finset.range n, ‖T (spike j) i‖ ≤ b) ∧
  (∀ j n, ∑ i ∈ Finset.range n, ‖T (spike j) i‖ ≤ b)

theorem Balls.schur {T : Module.End ℂ Seq} {b : ℝ} (h : Balls T b) : Schur T b := by
  constructor
  · intro i n
    let f := fun j => T (spike j) i
    let x : Seq := ∑ j ∈ Finset.range n, phase (f j) • spike j
    have hx (k) : ‖x k‖ ≤ 1 := by
      have e : x k = if k < n then phase (f k) else 0 := by
        simp [x,Finset.sum_apply,spike,mul_ite]
      rw [e]
      split
      · exact phase_le _
      · simp
    have e : T x i = ∑ j ∈ Finset.range n, phase (f j) * f j := by
      simp [x,map_sum,Finset.sum_apply,map_smul,f]
    have h' := h.1 x hx i
    rw [e,real_sum] at h'
    exact h'
  · intro j n
    refine h.2 (spike j) (fun k => ?_) n
    simp only [spike,apply_ite norm,norm_zero,norm_one,Finset.sum_ite_eq']
    split <;> norm_num

theorem transfer (hd : 0 < d) {b : ℝ} {T : Module.End ℂ Seq} {F : Blocks → Blocks}
    (small : Small d F b) (act : ∀ x, T x = flat d (F (chunk d x))) : Balls T b := by
  constructor
  · intro x hx i
    rw [act]
    exact ((F (chunk d x) (i/d)).norm_coe_le_norm (i%d)).trans
      ((small _).1 (chunk_sup hx d) _)
  · intro x hx n
    rw [act]
    exact flat_sum hd ((small _).2 (chunk_sum hx d)) n

def coeffs (d : ℕ) (g : ℕ → Functional) : Seq := fun i => g (i/d) (atom (i%d))

theorem coeffs_at (g : ℕ → Functional) (j : ℕ) {i : ℕ} (hi : i < d) :
    coeffs d g (j*d+i) = g j (atom i) := by
  rw [coeffs,add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

theorem functional_sum (g : Functional) (d : ℕ) :
    ∑ i ∈ Finset.range d, ‖g (atom i)‖ ≤ ‖g‖ := by
  let f := fun j => g (atom j)
  let y := ∑ i ∈ Finset.range d, phase (f i) • atom i
  have le : ‖y‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro k
    have e : y k = if k < d then phase (f k) else 0 := by
      change atRow k (∑ i ∈ Finset.range d, phase (f i) • atom i) = _
      simp [map_sum,map_smul,show ∀ i, atRow k (atom i) = spike i k from fun _ => rfl,spike,mul_ite]
    rw [e]
    split
    · exact phase_le _
    · simp
  have he : g y = ∑ i ∈ Finset.range d, phase (f i)*f i := by
    unfold y
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul];rfl
  have h := g.le_opNorm y
  rw [he,real_sum] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) le)

theorem flat_rows (hd : 0 < d) {g v : ℕ → Functional} (h : CloseRows g v ξ) :
    Summable (fun i => ‖coeffs d g i - coeffs d v i‖) ∧
      (∑' i, ‖coeffs d g i - coeffs d v i‖) < ξ := by
  let f := fun i => ‖coeffs d g i - coeffs d v i‖
  have le (n) : ∑ i ∈ Finset.range n, f i ≤ ∑' j, ‖g j - v j‖ := by
    have e : n ≤ n*d := Nat.le_mul_of_pos_right n hd
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono e)
      (fun i _ _ => norm_nonneg _)).trans ?_
    rw [group_sum]
    refine le_trans ?_ (h.1.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _))
    refine Finset.sum_le_sum fun j _ => le_trans ?_ (functional_sum (g j - v j) d)
    refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
    have e' := Finset.mem_range.mp hi
    rw [coeffs_at g j e',coeffs_at v j e']
    rfl
  have hs : Summable f := summable_of_sum_range_le (fun i => norm_nonneg _) le
  exact ⟨hs,(le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall le)).trans_lt h.2⟩

end Block
end Krylov
end TQ.Bands
end
