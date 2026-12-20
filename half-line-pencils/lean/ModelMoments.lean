module
public import SequenceGrowth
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


namespace Budget

def startVec (o : Old Ω) := columnVec o.P 0

def momentAt (o : Old Ω) (i : ℕ) :=
  o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i)

theorem col (P : Rows) (i : ℕ) : ⇑(columnVec P i) = P.linear (spike i) :=
  funext fun j => (P.spike_eq j i).symm

theorem undo_model (o : Old Ω) : o.U.linear * o.P.linear = 1 := by
  obtain ⟨c,_,hp,hu,_⟩ := at_cut o 0
  rw [← hp,← hu]
  exact c.undo

theorem forward_spike (o : Old Ω) (k : ℕ) :
    (forward o.l o.p ^ k) (spike 0) = (mass o.l o.p 0 k : ℂ) • spike k := by
  funext i
  by_cases hi : i < k
  · rw [forward_zero _ _ _ _ _ hi,Pi.smul_apply,spike,ite_eq_right hi.ne,smul_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [Nat.add_comm k,forward_value o.pos,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j = 0
  · subst j
    simp [spike,gain,mass,product]
  · simp [spike,hj]

theorem start_orbit (o : Old Ω) (k : ℕ) :
    (operator o ^ k) (startVec o) = (mass o.l o.p 0 k:ℂ) • columnVec o.P k := by
  have e : (op o ^ k) * o.P.linear = o.P.linear * forward o.l o.p ^ k := by
    by_cases h : k = 0
    · simp [h]
    rw [op,power_model _ _ (undo_model o) _ _ (by omega),mul_assoc,
      undo_model,mul_one]
  have f := DFunLike.congr_fun e (spike 0)
  rw [Module.End.mul_apply,Module.End.mul_apply,forward_spike,map_smul] at f
  ext i
  rw [(represents o).pow k,startVec,col]
  exact congrFun (f.trans (congrArg ((mass o.l o.p 0 k:ℂ) • ·) (col o.P k).symm)) i

theorem moment_eval (o : Old Ω) (k : ℕ) :
    o.ψ ((operator o ^ k) (startVec o)) = momentAt o k := by
  rw [start_orbit];rfl

theorem raw_bound (o : Old Ω) (k : ℕ) :
    ‖momentAt o k‖ ≤ (‖o.ψ‖ * ‖startVec o‖) * ‖operator o ^ k‖ := by
  rw [← moment_eval]
  exact (o.ψ.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ((operator o ^ k).le_opNorm _) (norm_nonneg _)).trans_eq
      (by ring))

variable {s y : State Ω} {n : ℕ} (v : Visit n s y)

include v in
theorem start_bound : ‖startVec y.o‖ ≤ ‖startVec s.o‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  rw [startVec,col,v.link.copied]
  let x := columnVec s.o.P 0
  have h := v.height
  change ‖(slot 0 x + slot v.link.H x) (i/v.link.d) (i%v.link.d)‖ ≤ ‖x‖
  rw [Pi.add_apply,slot,slot]
  split_ifs with a b
  · omega
  · rw [add_zero];exact x.norm_coe_le_norm _
  · rw [zero_add];exact x.norm_coe_le_norm _
  · rw [add_zero];exact (show ‖(0:Space) (i%v.link.d)‖ ≤ ‖x‖ by simp)

end Budget

end Block
end Krylov
end TQ.Bands
end
