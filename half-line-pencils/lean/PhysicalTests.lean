module
public import LastRecovery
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


def finalBlock (H d : ℕ) := Finset.image (fun i => H*d+i) (Finset.range d)

theorem final_index {i : ℕ} (h : i ∈ finalBlock H d) : i/d = H := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
  exact position _ (Finset.mem_range.mp hk)

def Tests (T : Module.End ℂ Seq) (d H : ℕ) (b M : ℝ) :=
  ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧
    (∀ q ∈ test, Polynomial.X^d ∣ q ∧
      Contractive (Polynomial.aeval T q) ∧ Endpoints (Polynomial.aeval T q)) ∧
    ∀ z ∈ admissible (Finset.range d) (finalBlock H d) b M, ∃ q ∈ test,
      Summable (fun j => Polynomial.aeval T q z.1 j * z.2 j) ∧
      μ ≤ (bilinear (Polynomial.aeval T q z.1) z.2).re

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

theorem physical_tests (hC : 1 ≤ C) (hη : 0 < η) (hβ : 0 < β) (hl : L ≤ H)
    {b : ℝ} (hM : 0 < M) (hb : 0 < b) (he : ε ≤ b/(2*M)) :
    let y := nextModel P hC hη
    Tests (model y.P y.U y.l y.p) d H b M := by
  intro y
  obtain ⟨r,v,hrv,hv,fa,fb,fr,la,defect⟩ := P.tails
  have v₀ : 0 ≤ v := (Finset.sum_nonneg (fun j _ =>
    le_trans (norm_nonneg _) (le_max_left _ _))).trans (defect.1 0)
  have r₁ := le_max_left (1:ℝ) r
  have r₂ := le_max_right (1:ℝ) r
  have small : v * max 1 r < b/(2*M) := by
    rw [mul_comm]
    rcases max_choice (1:ℝ) r with h|h
    · rw [h,one_mul];exact hv.trans_le he
    · rw [h];exact hrv.trans_le he
  have widen {f : Fin (H+1) → Fin (H+1) → ℝ} (a : Both f r) : Both f (max 1 r) :=
    ⟨fun i => (a.1 i).trans r₂,fun j => (a.2 j).trans r₂⟩
  obtain ⟨front,hf⟩ := first_flag P hC r₁ v₀ (widen fa) (widen fb) fr
  obtain ⟨rear,hg⟩ := last_flag P hC hl r₁ v₀ (widen fa) (widen fb) la
  exact P.data.data.tests (c.pos.trans P.data.larger) hη hρ hβ hM hb
    (frontRows P hC) (backRows P hC) (transFront P hC)
    (undo_rows P hC) (front_rev P hC) front rear
    (s := Finset.range d) (t := finalBlock H d)
    (fun i hi => (hf i (Finset.mem_range.mp hi)).trans_lt small)
    (fun j hj => (hg j (final_index hj)).trans_lt small)

/-- The same successor used in the schedule has the finite separating
family in (4.4) for the indicated thresholds. -/
theorem Link.tests {s : Choice} {o y : Old Ω} (p : Link s o y)
    {b : ℝ} (hM : 0 < M) (hb : 0 < b) (he : s.tail ≤ b/(2*M)) :
    Tests (model y.P y.U y.l y.p) p.d p.H b M := by
  have hl : p.L ≤ p.H := by have := p.diag.length;omega
  have e := physical_tests p.step p.hC p.hη p.hβ hl hM hb
    ((min_le_left _ _).trans he)
  exact (congrArg (fun z : Old Ω => Tests (model z.P z.U z.l z.p) p.d p.H b M)
    p.same).mpr e

end Block
end Krylov
end TQ.Bands
end
