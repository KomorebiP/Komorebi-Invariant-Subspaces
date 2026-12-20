module
public import RowTranspose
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


def matrixEnd (B : BlockMatrix H) : Module.End ℂ Blocks where
  toFun := action B
  map_add' x y := by
    funext i
    simp only [action,Pi.add_apply]
    split
    · simp [map_add,Finset.sum_add_distrib]
    · rfl
  map_smul' z x := by
    funext i
    simp only [action,Pi.smul_apply,RingHom.id_apply]
    split
    · simp [map_smul,Finset.smul_sum]
    · rfl

def boundedEnd (B : BlockMatrix H) : Module.End ℂ Blocks where
  toFun := finiteAct B
  map_add' x y := by
    funext i
    simp only [finiteAct,Pi.add_apply]
    split
    · exact congrFun (map_add (matrixEnd B) x y) i
    · rw [add_zero]
  map_smul' z x := by
    funext i
    simp only [finiteAct,Pi.smul_apply,RingHom.id_apply]
    split
    · exact congrFun (map_smul (matrixEnd B) z x) i
    · rw [smul_zero]

def mat (t : Op Space) (B : Square H) := matrixEnd (substMatrix H t B)

theorem mat_mul (t : Op Space) (B E : Square H) :
    mat t B * mat t E = mat t (B*E) := by
  ext x : 1
  unfold mat
  rw [map_mul]
  exact action_mul _ _ _

theorem mat_one (t : Op Space) (H : ℕ) : mat t (1 : Square H) = 1 := by
  ext x : 1
  unfold mat
  rw [map_one]
  exact action_id _

theorem mat_local (t : Op Space) (B : Square H) : Local H (mat t B) :=
  local_matrix (substMatrix H t B) fun _ => rfl

variable {t : Op Space} {b v : ℝ}

theorem mat_bound (hd : 0 < d) (ht : ∀ x, Inside d (t x)) (B : Square H)
    (hb : 1 ≤ b) (h : Both (fun i j => joint d t (B i j)) b) :
    Schur (asSeq d (mat t B)) (b*1) := by
  apply Balls.schur
  refine transfer hd (F := mat t B) ?_ fun _ => rfl
  exact fun _ => ⟨matrix_sup hb t B h,matrix_sum hb ht B h⟩

theorem restrict_bound (hd : 0 < d) (ht : ∀ x, Inside d (t x)) (B : Square H)
    (hv : 0 ≤ v) (h : Both (fun i j => joint d t (B i j)) v) :
    Schur (asSeq d (boundedEnd (substMatrix H t B))) v :=
  (transfer hd (finite_polynomial ht B h hv) fun _ => rfl).schur

theorem mat_entry (hd : 0 < d) (B : BlockMatrix H) (i j : ℕ) (hi : i/d ≤ H) :
    asSeq d (matrixEnd B) (spike j) i =
      ∑ k : Fin (H+1), if k.val = j/d then
        B ⟨i/d,by omega⟩ k (atom (j%d)) (i%d) else 0 := by
  change atRow (i%d) (action B (chunk d (atom j)) (i/d)) = _
  let m : Fin (H+1) := ⟨i/d,by omega⟩
  rw [chunk_atom hd]
  change atRow (i%d) (action B _ m.val) = _
  rw [action_at,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slot]
  split
  · rfl
  · rw [map_zero,map_zero]

theorem mat_far (hd : 0 < d) (B : BlockMatrix H) (i j : ℕ) (hi : H < i/d)
    (he : i/d ≠ j/d) : asSeq d (matrixEnd B) (spike j) i = 0 := by
  change action B (chunk d (atom j)) (i/d) (i%d) = _
  rw [chunk_atom hd,action,dite_eq_right hi.not_ge,slot,ite_eq_right he]
  rfl

end Block
end Krylov
end TQ.Bands
end
