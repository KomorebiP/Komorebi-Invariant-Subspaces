module
public import HalfLineScalar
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

namespace Budget.Cells
open Realization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}

theorem carry (ha : spectralRadius ℂ A = 0)
    {y : E} {ψ : E →L[ℂ] ℂ} (U : (Op E)ˣ)
    (hy : (U : Op E) x = y) (hf : ∀ v, ψ ((U : Op E) v) = φ v) :
    let B := (U : Op E) * A * ↑U⁻¹
    spectralRadius ℂ B = 0 ∧
      (∀ k : ℕ, ψ ((B^k) y) = φ ((A^k) x)) ∧ det B y ψ = det A x φ := by
  let B := (U : Op E) * A * ↑U⁻¹
  have hb : spectralRadius ℂ B = 0 := by
    unfold B spectralRadius
    rw [quasispectrum_eq_spectrum_union_zero,spectrum.units_conjugate,
      ← quasispectrum_eq_spectrum_union_zero]
    exact ha
  have hpow (k : ℕ) : ψ ((B^k) y) = φ ((A^k) x) := by
    rw [← hy,show B^k = _ from U.conj_pow A k]
    change ψ ((((U : Op E) * A^k * ↑U⁻¹) * U) x) = _
    rw [mul_assoc,Units.inv_mul,mul_one]
    exact hf _
  refine ⟨hb,hpow,?_⟩
  · funext z
    have hser := Transform.expansion B y ψ hb z
    simp_rw [hpow] at hser
    exact congrArg (fun t : ℂ => 1-t) (hser.unique (Transform.expansion A x φ ha z))


omit [CompleteSpace E] in
theorem spectral_point {w : ℂ} (h : w ∈ Eigenvalues A) : w ∈ spectrum ℂ A := by
  obtain ⟨_,y,hy,he⟩ := h
  intro hu
  let L := algebraMap ℂ (Op E) w - A
  have hk : IsUnit L := hu
  have hz : L y = 0 := by
    change w • y - A y = 0
    rw [he,sub_self]
  apply hy
  have e : ((↑(hk.unit⁻¹) : Op E) * L) y = 0 := by rw [mul_apply_eq_comp,hz,map_zero]
  rw [hk.val_inv_mul] at e
  exact e

theorem zero_at_two {B : Gauge.Family}
    (h : Clusters (SimpleSet A x φ) (Gauge.auxiliary B)) :
    0 ∈ spectrum ℂ (A + (2:ℂ) • φ.smulRight x) := by
  rw [← (spectrum.isClosed _).closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j,hj,hc⟩ := h 0
  have hit := hc {(2:ℂ)} isCompact_singleton (by simp)
  obtain ⟨n,hn,hs⟩ := (hit.and (hj.tendsto_atTop.eventually
    ((Gauge.auxiliary B).shrinks 0 ε hε))).exists
  obtain ⟨f,_,hf⟩ := hn 2 rfl
  have pos : 0 < (Gauge.auxiliary B).q 0 (j n) := by
    exact Nat.ceil_pos.mpr (div_pos (Gauge.sp _) (B.pos _ _ (Gauge.lp _ _)))
  let i : Fin ((Gauge.auxiliary B).q 0 (j n)) := ⟨0,pos⟩
  refine ⟨f i,spectral_point (hf i).2.1,?_⟩
  rw [dist_zero_left]
  exact hs _ (hf i).1

/-- A missing zero at any coupling would give two incompatible
rank-one resolvent equations, from couplings zero and two. -/
theorem zero_at_all [Nontrivial E] (ha : spectralRadius ℂ A = 0)
    (ht : 0 ∈ spectrum ℂ (A + (2:ℂ) • φ.smulRight x)) (s : ℂ) :
    0 ∈ spectrum ℂ (A + s • φ.smulRight x) := by
  let T := A + s • φ.smulRight x
  by_contra hb
  have a := (rank_one_spectrum T x φ (-s) 0 hb).mp (by simp [T,spectrum_base A ha])
  have b := (rank_one_spectrum T x φ (2-s) 0 hb).mp (by
    rw [show T + (2-s) • φ.smulRight x = A + (2:ℂ) • φ.smulRight x by
      unfold T;rw [sub_smul];abel]
    exact ht)
  have z : φ (resolvent T (0:ℂ) x) = 0 := by linear_combination b / 2 - a / 2
  rw [z,mul_zero] at a
  exact zero_ne_one a

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
