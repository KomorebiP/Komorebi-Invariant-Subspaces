module
public import AdmissibleRows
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


def synth (F : Frame) (d : ℕ) : Op Space :=
  ∑ i ∈ Finset.range d, (atRow i).smulRight (F.x i)

def analyze (F : Frame) (d : ℕ) : Op Space :=
  ∑ i ∈ Finset.range d, (F.r i).smulRight (atom i)

theorem synth_eval (F : Frame) (d : ℕ) (x : Space) :
    synth F d x = ∑ i ∈ Finset.range d, x i • F.x i := by
  simp only [synth,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem analyze_eval (F : Frame) (d : ℕ) (x : Space) (i : ℕ) :
    analyze F d x i = if i < d then F.r i x else 0 := by
  change atRow i (analyze F d x) = _
  simp only [analyze,sum_apply,ContinuousLinearMap.smulRight_apply,map_sum,map_smul]
  simp [show ∀ j, atRow i (atom j) = spike j i from fun _ => rfl,spike,mul_ite]

theorem analyze_inside (F : Frame) (d : ℕ) (x : Space) : Inside d (analyze F d x) := by
  intro i hi
  rw [analyze_eval,ite_eq_right (by omega)]

theorem coordinates (F : Frame) {x : Space} (h : Inside d x) :
    analyze F d (synth F d x) = x := by
  ext i
  rw [analyze_eval]
  split
  next hi => simp [synth_eval,map_sum,map_smul,F.dual,spike,mul_ite,hi]
  · exact (h i (by omega)).symm

variable {c : Cut} {hρ : 0 < ρ}

theorem rebuild (hd : c.m ≤ d) {x : Space} (h : Inside d x) :
    synth (c.basis hρ) d (analyze (c.basis hρ) d x) = x := by
  rw [synth_eval]
  have e : ∑ i ∈ Finset.range d, analyze (c.basis hρ) d x i • (c.basis hρ).x i =
      Cut.project (c.basis hρ) d x :=
    Finset.sum_congr rfl fun i hi => by rw [analyze_eval,ite_eq_left (Finset.mem_range.mp hi)]
  rw [e]
  ext i
  rw [Cut.basis,c.reassemble hρ (c.factor_pos hρ) hd]
  split
  · rfl
  · exact (h i (by omega)).symm

theorem synth_inside (c : Cut) (hρ : 0 < ρ) (hd : c.m ≤ d) (x : Space) :
    Inside d (synth (c.basis hρ) d x) := by
  rw [synth_eval]
  apply inside_sum
  intro j hj i hi
  rw [BoundedContinuousFunction.smul_apply]
  change x j • c.primal ρ (c.factor ρ) j i = 0
  rw [Cut.primal,BoundedContinuousFunction.smul_apply]
  rw [Finset.mem_range] at hj
  split
  · change x j • ((c.scale ρ (c.factor ρ) j:ℂ) • c.P.A i j) = 0
    rw [c.left _ (by omega) _ (by omega),smul_zero,smul_zero]
  · change x j • ((c.scale ρ (c.factor ρ) j:ℂ) • spike j i) = 0
    rw [spike,ite_eq_right (by omega),smul_zero,smul_zero]

def fee (a : Op Space) (d : ℕ) := 1 + ‖a‖ + (d:ℝ)*‖a‖

theorem fee_pos (a : Op Space) (d : ℕ) : 0 < fee a d := by unfold fee;positivity

theorem repeated_sup (a : Op Space) (d : ℕ) {x : Blocks} (h : Sup x M) :
    Sup (repeated a x) (fee a d * M) := by
  intro i
  refine (a.le_opNorm (x i)).trans (mul_le_mul ?_ (h i) (norm_nonneg _) (fee_pos a d).le)
  unfold fee
  linarith [show 0 ≤ (d:ℝ)*‖a‖ by positivity]

theorem repeated_sum {a : Op Space} (ha : ∀ x, Inside d (a x))
    {x : Blocks} (h : Sum d x M) :
    Sum d (repeated a x) (fee a d * M) := by
  refine ⟨fun i => ha _,fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 n) (fee_pos a d).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => action_size a (fun j _ => ?_) (h.1 i)
  calc
    size₁ d (a (atom j)) ≤ ∑ _k ∈ Finset.range d, ‖a‖ :=
      Finset.sum_le_sum fun k _ => ((a (atom j)).norm_coe_le_norm k).trans
        ((a.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _)))
    _ ≤ fee a d := by simp [fee];linarith [norm_nonneg a]

end Block
end Krylov
end TQ.Bands
end
