module
public import TriangularBlocks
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


variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

variable {b v : ℝ} (hC : 1 ≤ C)

def transFront (hC : 1 ≤ C) := revRows (c.pos.trans P.data.larger) (local_make P)
  (mul_pos (one_pos.trans_le hC) (mul_pos (fee_pos _ _) one_pos)) (schur_make P hC)

theorem front_rev : Rev (frontRows P hC) (transFront P hC) := fun _ _ => rfl

theorem make_after_bound (A : Square H) (hb : 1 ≤ b)
    (ha : Both (fun i j => joint d ((c.basis hρ).step d) (A i j)) b) (hC : 1 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ Schur
      (asSeq d (mat ((c.basis hρ).step d) A * make P)) r := by
  let F := c.basis hρ
  have ht := step_inside c hρ P.data.larger.le
  refine ⟨b*(C*(fee (synth F d) d*1)),mul_pos (one_pos.trans_le hb)
    (mul_pos (one_pos.trans_le hC) (mul_pos (fee_pos _ _) one_pos)),?_⟩
  refine Balls.schur (transfer (c.pos.trans P.data.larger)
    (F := (mat (F.step d) A * make P : Module.End ℂ Blocks)) ?_ (fun _ => rfl))
  intro x
  exact ⟨fun hx => matrix_sup hb _ A ha
    (matrix_sup hC _ (V H σ) P.front (repeated_sup _ _ hx)),
    fun hx => matrix_sum hb ht A ha (matrix_sum hC ht (V H σ) P.front
      (repeated_sum (synth_inside c hρ P.data.larger.le) hx))⟩

theorem read_after_bound (A : Square H) (hb : 1 ≤ b)
    (ha : Both (fun i j => joint d ((c.basis hρ).step d) (A i j)) b) (hC : 1 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ Schur
      (asSeq d (readBack P * mat ((c.basis hρ).step d) A)) r := by
  let F := c.basis hρ
  have ht := step_inside c hρ P.data.larger.le
  refine ⟨fee (analyze F d) d * (C*(b*1)),mul_pos (fee_pos _ _)
    (mul_pos (one_pos.trans_le hC) (mul_pos (one_pos.trans_le hb) one_pos)),?_⟩
  refine Balls.schur (transfer (c.pos.trans P.data.larger)
    (F := (readBack P * mat (F.step d) A : Module.End ℂ Blocks)) ?_ (fun _ => rfl))
  intro x
  exact ⟨fun hx => repeated_sup _ _ (matrix_sup hC _ (back H σ d) P.reverse
    (matrix_sup hb _ A ha hx)),
    fun hx => repeated_sum (analyze_inside _ _) (matrix_sum hC ht (back H σ d) P.reverse
      (matrix_sum hb ht A ha hx))⟩

theorem asSeq_mul {T U : Module.End ℂ Blocks}
    (h : ∀ x, Supported d x → Supported d (U x)) :
    asSeq d (T*U) = asSeq d T * asSeq d U :=
  LinearMap.ext fun x => (flatten_mul T U h x).symm

end Block
end Krylov
end TQ.Bands
end
