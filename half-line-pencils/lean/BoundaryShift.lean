module
public import NextModel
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


theorem position (j : ℕ) {i : ℕ} (hi : i < d) : (j*d+i)/d = j := by
  rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]

theorem within {l : ℕ → ℝ} (hl : ∀ j, 0 < l j) (x : Seq) (j : ℕ)
    {i : ℕ} (hi : i+1 < d) :
    chunk d (forward l d x) j (i+1) = chunk d x j i := by
  rw [chunk_at,ite_eq_left hi,chunk_at,ite_eq_left (by omega),← add_assoc]
  change (gamma l d (j*d+i):ℂ)*x (j*d+i) = _
  rw [gamma_eq hl (by omega),add_assoc,position j hi,position j (by omega : i < d),
    ite_eq_left rfl,Complex.ofReal_one,one_mul]

theorem across {l : ℕ → ℝ} (hl : ∀ j, 0 < l j) (x : Seq) (j : ℕ) (hd : 0 < d) :
    chunk d (forward l d x) (j+1) 0 = (l j : ℂ)*chunk d x j (d-1) := by
  have endpt : d-1+1 = d := by omega
  rw [chunk_at,ite_eq_left hd,add_zero,chunk_at,ite_eq_left (by omega)]
  rw [show (j+1)*d = j*d+(d-1)+1 by rw [Nat.succ_mul,add_assoc,endpt]]
  change (gamma l d (j*d+(d-1)):ℂ)*x (j*d+(d-1)) = _
  rw [gamma_eq hl hd,add_assoc,endpt,← Nat.succ_mul,Nat.mul_div_cancel _ hd,
    position j (by omega : d-1 < d),ite_eq_right (by omega)]

theorem r_synth (F : Frame) (x : Space) {i : ℕ} (hi : i < d) :
    F.r i (synth F d x) = x i := by
  simp [synth_eval,map_sum,map_smul,F.dual,spike,mul_ite,hi]

theorem apply_synth (F : Frame) {l : ℕ → ℝ} (hl : ∀ j, 0 < l j)
    (x : Seq) (hd : 0 < d) (j : ℕ) :
    synth F d (chunk d (forward l d x) j) =
      F.step d (synth F d (chunk d x j)) + chunk d (forward l d x) j 0 • F.x 0 := by
  rw [synth_eval,Frame.step,sum_apply]
  conv_lhs =>
    arg 1
    rw [show d = d-1+1 by omega]
  rw [Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [ContinuousLinearMap.smulRight_apply,r_synth _ _ (by omega),within hl _ _ (by omega)]

theorem coupled_forward (F : Frame) {e : ℝ} (hd : 0 < d) (hl : ∀ j, 0 < e*u j)
    (x : Seq) :
    repeated (synth F d) (chunk d (forward (fun j => e*u j) d x)) =
      coupled F e u d (repeated (synth F d) (chunk d x)) := by
  funext j
  change synth F d _ = blockMap F e u d _ j
  rw [apply_synth F hl x hd]
  cases j with
  | zero =>
    rw [chunk_at,ite_eq_left hd,zero_mul,zero_add,
      show forward (fun j => e*u j) d x 0 = 0 by rfl,zero_smul,add_zero]
    rfl
  | succ j =>
    rw [across hl _ _ hd,Complex.ofReal_mul,blockMap]
    have a : F.r (d-1) (repeated (synth F d) (chunk d x) j) = chunk d x j (d-1) :=
      r_synth _ _ (by omega)
    rw [a]
    rfl

end Block
end Krylov
end TQ.Bands
end
