module
public import SignedDiagonal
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


theorem finite_sub (U V : BlockMatrix H) (x : Blocks) :
    finiteAct (U - V) x = finiteAct U x - finiteAct V x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change finiteAct (U-V) x k.val = finiteAct U x k.val - finiteAct V x k.val
    simp only [finite_at,Matrix.sub_apply,sub_apply,Finset.sum_sub_distrib]
  · simp [finiteAct,hi]

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}

theorem split_moved (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (he : ∀ i < H, P.data.data.u i = β/32) (x : Blocks) :
    let t := (c.basis hρ).step d
    let a := (c.basis hρ).step c.m
    let z := ((β/32:ℝ):ℂ)
    moved P x - signed H a x =
      diagError H σ (β/32) a t x + z • finiteAct (substMatrix H t (J H)) x +
        -(z • finiteAct (substMatrix H t (A H σ - W H σ)) x) +
        outsideMove H P.data.data.u (action (substMatrix H t (back H σ d)) x) := by
  intro t a z
  rw [moved_formula P he,← diagonal_form,map_sub,finite_sub,smul_sub]
  unfold a t z
  abel

def Second (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start) :=
  ∃ b : ℝ, b < ξ ∧ Small d
    (fun x => moved P x - signed H ((c.basis hρ).step c.m) x) b ∧
    ∀ x, Supported d x → (P.S ^ d) x = (amp η ρ d:ℂ) • moved P x

theorem second_estimate (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (hε : ε ≤ 1)
    (hC : 1 ≤ C) (hβ : 0 < β) (hβ' : β < ξ/32) (hr : ρ < ξ/4)
    (diag : Diagonal (β/32) τ L H σ)
    (hw : ∀ j, w j ≤ β) (he : ∀ i < H, w i = β/32)
    (hb : w H * C ≤ β) (hs : H ≤ start)
    (hp : 0 < M) (hm : τ*M ≤ ξ/4)
    (h1 : ‖(c.basis hρ).step d‖ ≤ M)
    (h2 : ∀ x, Inside d x → size₁ d ((c.basis hρ).step d x) ≤ M*size₁ d x) :
    Second P := by
  let t := (c.basis hρ).step d
  let z := ((β/32:ℝ):ℂ)
  have h := step_inside c hρ P.data.larger.le
  have hu (j) : 0 < P.data.data.u j ∧ P.data.data.u j ≤ β :=
    ⟨(P.data.data.pos j).1,(P.data.data.pos j).2.trans (hw j)⟩
  have init (j) (hj : j < H) : P.data.data.u j = β/32 :=
    (P.data.data.early j (hj.trans_le hs)).1.trans (he j hj)
  have low := (mul_le_mul_of_nonneg_right (P.data.data.pos H).2
    (show 0 ≤ C by linarith)).trans hb
  have front := diag_small hρ P.data.larger (by positivity : 0 < β/32) diag hp hm hr.le h1 h2
  have shift := (finite_polynomial h (J H) (Jcost _ _ _) zero_le_one).scale z
  obtain ⟨b,v,_,vlt,_,_,_,_,defect⟩ := P.tails
  have hv : 0 ≤ v := (Finset.sum_nonneg (fun j _ =>
    le_trans (norm_nonneg _) (le_max_left _ _))).trans (defect.1 0)
  have err := ((finite_polynomial h (A H σ-W H σ) defect hv).scale z).neg
  have tail := outside_estimate h (back H σ d) P.reverse hC hβ hu low
  refine ⟨ξ/4 + ‖z‖*1 + ‖z‖*v + (β+β),?_,?_,moved_power P⟩
  · have n : ‖z‖ = β/32 := by
      unfold z;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [n]
    nlinarith [mul_lt_mul_of_pos_left (vlt.trans_le hε) hβ]
  · intro x
    simp only [split_moved P init]
    exact (((front.add shift).add err).add tail) x

end Block
end Krylov
end TQ.Bands
end
