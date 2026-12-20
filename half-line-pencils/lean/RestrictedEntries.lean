module
public import MatrixEntries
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


open scoped Classical in
def masked (R : Fin (H+1) → Fin (H+1) → Prop) (A : Square H) : Square H :=
  Matrix.of fun i j => if R i j then A i j else 0

open scoped Classical in
theorem leakage_bound {t : Op Space} {v : ℝ}
    (hd : 0 < d) (ht : ∀ x, Inside d (t x)) (A : Square H)
    (R : Fin (H+1) → Fin (H+1) → Prop) [DecidableRel R] (hv : 0 ≤ v)
    (h : Both (fun i j => if R i j then joint d t (A i j) else 0) v) :
    Schur (asSeq d (boundedEnd (substMatrix H t (masked R A)))) v := by
  apply restrict_bound hd ht _ hv
  have eq (i j) : joint d t (masked R A i j) = if R i j then joint d t (A i j) else 0 := by
    rw [masked,Matrix.of_apply]
    by_cases hr : R i j
    · rw [ite_eq_left hr,ite_eq_left hr]
    · rw [ite_eq_right hr,ite_eq_right hr]
      simp [joint,evaluated]
  simp only [eq]
  exact h

theorem masked_entry (hd : 0 < d) (t : Op Space) (A : Square H)
    (R : Fin (H+1) → Fin (H+1) → Prop) (i j : ℕ) (hi : i/d ≤ H)
    (h : ∀ k : Fin (H+1), k.val = j/d → R ⟨i/d,by omega⟩ k) :
    asSeq d (mat t A) (spike j) i =
      asSeq d (boundedEnd (substMatrix H t (masked R A))) (spike j) i := by
  classical
  let M := substMatrix H t (masked R A)
  have e : asSeq d (boundedEnd M) (spike j) i = asSeq d (matrixEnd M) (spike j) i := by
    change finiteAct M _ (i/d) (i%d) = _
    rw [finiteAct,ite_eq_left hi]
    rfl
  rw [e,mat,mat_entry hd _ i j hi,mat_entry hd _ i j hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  next he =>
    unfold M
    rw [subst_entry,subst_entry,masked,Matrix.of_apply,ite_eq_left (h k he)]
  · rfl

theorem first_leak {t : Op Space} {v : ℝ} (hd : 0 < d) (ht : ∀ x, Inside d (t x))
    (A : Square H) (hv : 0 ≤ v)
    (h : Both (fun i j => if i.val = 0 ∧ L ≤ j.val then joint d t (A i j) else 0) v)
    {i : ℕ} (hi : i < d) (s : Finset ℕ) (hs : ∀ j ∈ s, L*d ≤ j) (n : ℕ)
    (hn : s ⊆ Finset.range n) :
    ∑ j ∈ s, ‖asSeq d (mat t A) (spike j) i‖ ≤ v := by
  let R := fun i j : Fin (H+1) => i.val = 0 ∧ L ≤ j.val
  let _inst : DecidableRel R := fun i j => by unfold R; infer_instance
  have le := (leakage_bound hd ht A R hv h).1 i n
  refine le_trans ?_ le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => norm_nonneg _))
  refine le_of_eq (Finset.sum_congr rfl fun j hj => congrArg norm
    (masked_entry hd t A R i j (by rw [Nat.div_eq_of_lt hi];omega) ?_))
  intro k hk
  exact ⟨Nat.div_eq_of_lt hi,by rw [hk]; exact (Nat.le_div_iff_mul_le hd).mpr (hs _ hj)⟩

theorem last_leak {t : Op Space} {v : ℝ} (hd : 0 < d) (ht : ∀ x, Inside d (t x))
    (A : Square H) (hv : 0 ≤ v)
    (h : Both (fun i j => if i.val ≤ L ∧ j.val = H then joint d t (A i j) else 0) v)
    (hl : L ≤ H) {j : ℕ} (hj : j/d = H) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < L*d+d) (n : ℕ) (hn : s ⊆ Finset.range n) :
    ∑ i ∈ s, ‖asSeq d (mat t A) (spike j) i‖ ≤ v := by
  let R := fun i j : Fin (H+1) => i.val ≤ L ∧ j.val = H
  let _inst : DecidableRel R := fun i j => by unfold R; infer_instance
  have le := (leakage_bound hd ht A R hv h).2 j n
  refine le_trans ?_ le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => norm_nonneg _))
  refine le_of_eq (Finset.sum_congr rfl fun i hi => congrArg norm ?_)
  have e : i/d < L+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_mul];exact hs i hi)
  exact masked_entry hd t A R i j (by omega) fun k hk => ⟨Nat.le_of_lt_succ e,hk.trans hj⟩

end Block
end Krylov
end TQ.Bands
end
