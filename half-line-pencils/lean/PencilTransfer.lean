module
public import PairedConstruction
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
open Realization ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
structure PencilData (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) : Prop where
  quasi : spectralRadius ℂ A = 0
  base : spectrum ℂ A = {0}
  zero : ∀ s : ℂ, 0 ∈ spectrum ℂ (A + s • φ.smulRight x)
  moments : ∀ i ≤ K, φ ((A^i) x) = c i
  extra : φ ((A^(K+1)) x) = 1
  prescribed : spectrum ℂ (A + φ.smulRight x) = insert 0 {w | μ w ≠ 0}
  multiplicities : ∀ w, μ w ≠ 0 → Multiplicity (A + φ.smulRight x) w (μ w)
  eigenspaces : ∀ w, μ w ≠ 0 → ∃ u : E, u ≠ 0 ∧ (A + φ.smulRight x) u = w • u ∧
    ∀ v, (A + φ.smulRight x) v = w • v → ∃ t : ℂ, v = t • u
  localized : Clusters (SimpleSet A x φ) req



theorem transfer_spectrum {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) {K : ℕ} {c : ℕ → ℂ}
    {req : Requests} {b : Gauge.Family} {G : ℂ → ℂ}
    (hq : spectralRadius ℂ A = 0) (hd : det A x φ = G)
    (p : Scalar.Prescription μ K c (Reduction.expanded req b) G)
    (hcoef : ∀ i, φ ((A^i) x) = Jet.coeffAt (fun z => 1-G z) (i+1)) :
    PencilData A x φ μ K c req ∧ Gauge.Conclusion (SimpleSet A x φ) b := by
  let _ : Nontrivial E := ⟨(A^(K+1)) x,0,by
    intro h
    have e := (hcoef _).trans p.extra
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  have ne (w : ℂ) (hn : μ w ≠ 0) : w ≠ 0 := fun e => hn (e.symm ▸ hm.1)
  have test (w : ℂ) (hw : w ≠ 0) : w ∈ spectrum ℂ (A + φ.smulRight x) ↔ μ w ≠ 0 := by
    simpa only [one_smul,hd,sub_self,zero_add,one_mul,p.zeros w hw] using spectral_test A x φ hq hw 1
  obtain ⟨hc',hg'⟩ := Gauge.separate (Realization.clusters hq hd p.entire p.clusters)
  have hz := zero_at_all hq (zero_at_two (Gauge.separate hg').1)
  refine ⟨⟨hq,spectrum_base A hq,hz,
    fun i hi => (hcoef i).trans (p.moments i hi),
    (hcoef _).trans p.extra,?_,fun w h =>
      Realization.order hq hd (ne w h) h (p.order w (ne w h)),?_,hc'⟩,Gauge.consequence hg'⟩
  · ext w
    by_cases h : w = 0
    · subst w;simpa using hz 1
    · simp [h,test w h]
  · intro w hn
    have hw := ne w hn
    have spec : w ∈ spectrum ℂ (A + (1:ℂ) • φ.smulRight x) := by
      rw [one_smul]; exact (test w hw).mpr hn
    obtain ⟨u,hu,he⟩ := Transform.eigen A x φ hq hw spec
    refine ⟨u,hu,by simpa using he,?_⟩
    have eq := geometric (Transform.outside A hq hw) u he
    have nz : (1:ℂ) * φ u ≠ 0 := by
      intro h
      rw [h,zero_smul] at eq
      exact hu eq
    intro v hv
    rw [← one_smul ℂ (φ.smulRight x)] at hv
    refine ⟨(1*φ v)/(1*φ u),?_⟩
    conv => rhs; arg 2; rw [eq]
    rw [smul_smul,div_mul_cancel₀ _ nz]
    exact geometric (Transform.outside A hq hw) v hv



theorem transfer_det {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    {T : Op OneSpace} {e : OneSpace} {g : Row} (ht : spectralRadius ℂ T = 0)
    (ha : spectralRadius ℂ A = 0) (h : ∀ n : ℕ, φ ((A^n) x) = g ((T^n) e)) :
    det A x φ = det T e g := by
  funext z
  have hs := Transform.expansion A x φ ha z
  simp_rw [h] at hs
  exact congrArg ((1:ℂ) - ·) (hs.unique (Transform.expansion T e g ht z))

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
