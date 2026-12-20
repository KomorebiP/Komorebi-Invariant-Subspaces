module
public import BoundaryShift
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


theorem layer_value (F : Frame) (d j : ℕ) (g : ℕ → Functional) (x : Space) :
    layer F d g j x = g j (synth F d (chunk d x j)) := by
  rw [layer,sum_apply,synth_eval,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_apply,map_smul,chunk_at,ite_eq_left (Finset.mem_range.mp hi),smul_eq_mul,
    smul_eq_mul,mul_comm]
  rfl

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

variable (hC : 1 ≤ C) (hη : 0 < η)

theorem next_row (x : Space) :
    HasSum (fun j => P.transported j (chunk d x j)) ((nextModel P hC hη).ψ x) := by
  let z := continuousRows (backRows P hC) x
  let g := P.data.data.g
  let F := c.basis hρ
  have h := (ContinuousLinearMap.apply ℂ ℂ z).hasSum
    (layers_sum P.data.data.finite F d).hasSum
  change HasSum (fun k => layer F d g k z) _ at h
  have hx : chunk d z = repeated (analyze F d) (P.change.symm (chunk d x)) := by
    unfold z
    rw [continuousRows_eval,back_linear]
    exact chunk_flat (read_inside P _ (supported_chunk d x))
  have hi : Supported d (P.change.symm (chunk d x)) :=
    action_preserves (step_inside c hρ P.data.larger.le) (back H σ d) (supported_chunk _ _)
  refine transport_sum (substMatrix H (F.step d) (back H σ d)) g (chunk d x) ?_
  convert h using 1
  funext j
  rw [layer_value,hx]
  exact (congrArg (g j) (rebuild (hρ := hρ) P.data.larger.le (hi j))).symm
  rfl

theorem next_operator :
    let O := nextModel P hC hη
    model O.P O.U O.l O.p = asSeq d P.S := by
  intro O
  let F := c.basis hρ
  let l := fun i => amp η ρ d * P.data.data.u i
  have hd := c.pos.trans P.data.larger
  have hl : ∀ i, 0 < amp η ρ d * P.data.data.u i := O.pos
  have e : asSeq d (make P) * forward l d = asSeq d P.S * asSeq d (make P) := by
    ext x : 1
    rw [flatten_mul _ _ (make_inside P),Module.End.mul_apply]
    change flat d (make P (chunk d (forward l d x))) = _
    rw [make_eq,make_eq,coupled_forward _ hd hl]
    change _ = flat d (P.change (coupled F (amp η ρ d) P.data.data.u d
      (P.change.symm (P.change (repeated (synth F d) (chunk d x))))))
    rw [P.change.symm_apply_apply]
  change (frontRows P hC).linear * forward l d * (backRows P hC).linear = _
  rw [front_linear,back_linear,e,mul_assoc,redo,mul_one]

theorem chunk_atom (hd : 0 < d) (i : ℕ) : chunk d (atom i) = slot (i/d) (atom (i%d)) := by
  funext j
  ext k
  rw [chunk_at,slot]
  by_cases hk : k < d
  · rw [ite_eq_left hk]
    have iff : j*d+k = i ↔ j = i/d ∧ k = i%d := by
      constructor
      · rintro rfl
        rw [position j hk,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl',rfl''⟩
        rw [rfl',rfl'',Nat.mul_comm,Nat.div_add_mod]
    change spike i (j*d+k) = _
    simp only [spike,iff]
    by_cases hj : j = i/d
    · rw [ite_eq_left hj]
      change _ = spike (i%d) k
      simp [spike,hj]
    · simp [hj]
  · rw [ite_eq_right hk]
    split
    · change 0 = spike (i%d) k
      rw [spike,ite_eq_right (by have := Nat.mod_lt i hd;omega)]
    · rfl

theorem next_coeff (i : ℕ) :
    (nextModel P hC hη).ψ (atom i) = coeffs d P.transported i := by
  have h := next_row P hC hη (atom i)
  rw [chunk_atom (c.pos.trans P.data.larger)] at h
  refine h.unique ?_
  convert hasSum_ite_eq (i/d) (coeffs d P.transported i) using 1
  funext j
  by_cases hj : j = i/d
  · subst j
    rw [slot,ite_eq_left rfl,ite_eq_left rfl];rfl
  · rw [slot,ite_eq_right hj,map_zero,ite_eq_right hj]

end Block
end Krylov
end TQ.Bands
end
