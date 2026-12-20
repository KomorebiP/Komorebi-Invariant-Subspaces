module
public import FrameCoordinates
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


theorem flatten_mul (T U : Module.End ℂ Blocks)
    (h : ∀ x, Supported d x → Supported d (U x)) (x : Seq) :
    (asSeq d T * asSeq d U) x = flat d (T (U (chunk d x))) := by
  change flat d (T (chunk d (flat d (U (chunk d x))))) = _
  rw [chunk_flat (h _ (supported_chunk d x))]

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

def make := P.change.toLinearMap * repeated (synth (c.basis hρ) d)
def readBack := repeated (analyze (c.basis hρ) d) * P.change.symm.toLinearMap

theorem make_eq (x : Blocks) :
    make P x = P.change (repeated (synth (c.basis hρ) d) x) := rfl

theorem read_eq (x : Blocks) :
    readBack P x = repeated (analyze (c.basis hρ) d) (P.change.symm x) := rfl

theorem local_make : Local H (make P) :=
  Local.mul (local_matrix (substMatrix H ((c.basis hρ).step d) (V H σ))
    fun _ => rfl) (local_repeat _ _)

theorem local_read : Local H (readBack P) :=
  Local.mul (local_repeat _ _) (local_matrix
    (substMatrix H ((c.basis hρ).step d) (back H σ d)) fun _ => rfl)

theorem make_inside (x : Blocks) (_ : Supported d x) : Supported d (make P x) :=
  action_preserves (step_inside c hρ P.data.larger.le) (V H σ)
    (x := repeated (synth (c.basis hρ) d) x) (fun _ => synth_inside c hρ P.data.larger.le _)

theorem read_inside (x : Blocks) (_ : Supported d x) : Supported d (readBack P x) :=
  fun _ => analyze_inside _ _ _

theorem undo : asSeq d (readBack P) * asSeq d (make P) = 1 := by
  ext x : 1
  rw [flatten_mul _ _ (make_inside P),make_eq,read_eq,P.change.symm_apply_apply]
  have h : repeated (analyze (c.basis hρ) d) (repeated (synth (c.basis hρ) d) (chunk d x))
      = chunk d x := funext fun i => coordinates _ (supported_chunk d x i)
  rw [h,flat_chunk (c.pos.trans P.data.larger)];rfl

theorem redo : asSeq d (make P) * asSeq d (readBack P) = 1 := by
  ext x : 1
  rw [flatten_mul _ _ (read_inside P),read_eq,make_eq]
  have hi : Supported d (P.change.symm (chunk d x)) :=
    action_preserves (step_inside c hρ P.data.larger.le) (back H σ d) (supported_chunk _ _)
  have h : repeated (synth (c.basis hρ) d) (repeated (analyze (c.basis hρ) d)
      (P.change.symm (chunk d x))) = P.change.symm (chunk d x) :=
    funext fun i => rebuild P.data.larger.le (hi i)
  rw [h,P.change.apply_symm_apply,flat_chunk (c.pos.trans P.data.larger)];rfl

theorem schur_make (hC : 1 ≤ C) :
    Schur (asSeq d (make P)) (C * (fee (synth (c.basis hρ) d) d * 1)) := by
  refine Balls.schur (transfer (c.pos.trans P.data.larger) (F := make P) ?_ (fun _ => rfl))
  intro x
  exact ⟨fun hx => matrix_sup hC _ (V H σ) P.front (repeated_sup _ _ hx),
    fun hx => matrix_sum hC (step_inside c hρ P.data.larger.le) (V H σ) P.front
      (repeated_sum (synth_inside c hρ P.data.larger.le) hx)⟩

theorem schur_read (hC : 1 ≤ C) :
    Schur (asSeq d (readBack P)) (fee (analyze (c.basis hρ) d) d * (C * 1)) := by
  refine Balls.schur (transfer (c.pos.trans P.data.larger) (F := readBack P) ?_ (fun _ => rfl))
  intro x
  exact ⟨fun hx => repeated_sup _ _ (matrix_sup hC _ (back H σ d) P.reverse hx),
    fun hx => repeated_sum (analyze_inside _ _) (matrix_sum hC
      (step_inside c hρ P.data.larger.le) (back H σ d) P.reverse hx)⟩

end Block
end Krylov
end TQ.Bands
end
