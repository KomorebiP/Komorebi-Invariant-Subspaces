module
public import SpectrumAtZero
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

/-- Spectral prescription and density of every nonzero polynomial orbit tail
on the Lebesgue half-line, for the same operator and fixed factors. -/
structure SpectrumData (A : Op OneSpace) (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (μ : ℂ → ℕ) (K : ℕ) (c : ℕ → ℂ)
    (req : Requests) : Prop where
  noInvariant : NoInvariant A
  injective : Function.Injective A
  tails : Pairing.NormTails A
  quasi : spectralRadius ℂ A = 0
  base : spectrum ℂ A = {0}
  zero : ∀ s : ℂ, 0 ∈ spectrum ℂ (A + s • φ.smulRight x)
  moments : ∀ i ≤ K, φ ((A^i) x) = c i
  extra : φ ((A^(K+1)) x) = 1
  prescribed : spectrum ℂ (A + φ.smulRight x) = insert 0 {w | μ w ≠ 0}
  multiplicities : ∀ w, μ w ≠ 0 → Multiplicity (A + φ.smulRight x) w (μ w)
  eigenspaces : ∀ w, μ w ≠ 0 → ∃ u : OneSpace, u ≠ 0 ∧ (A + φ.smulRight x) u = w • u ∧
    ∀ v, (A + φ.smulRight x) v = w • v → ∃ t : ℂ, v = t • u
  localized : Clusters (SimpleSet A x φ) req


theorem prescribe_one (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : x ≠ 0) (hf : φ ≠ 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = φ x)
    (req : Requests) (b : Gauge.Family) :
    ∃ A : Op OneSpace, SpectrumData A x φ μ K c req ∧ Gauge.Conclusion (SimpleSet A x φ) b := by
  let _ : Nontrivial OneSpace := ⟨x,0,hx⟩
  obtain ⟨T,e,g,M,hg,hb,_,_,_,htest,ht,p,hcoef⟩ := canonical hm K c (Reduction.expanded req b)
  let a := functional hg hb
  have extra : a ((T^(K+1)) e) = 1 := (hcoef _).trans p.extra
  have he : e ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at extra
    exact zero_ne_one extra
  have sep (v : OneSpace) (hv : v ≠ 0) : ∃ h : OneSpace →L[ℂ] ℂ, h v ≠ 0 := by
    obtain ⟨h,_,h'⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
    exact ⟨h,by rw [h'];exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)⟩
  have ha : ∃ v, a v ≠ 0 := ⟨_,extra.trans_ne one_ne_zero⟩
  have hφ : ∃ v, φ v ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  have pair : a e = φ x := by
    have h := (hcoef 0).trans ((p.moments 0 (Nat.zero_le _)).trans hc)
    rw [pow_zero] at h
    exact h
  obtain ⟨h,v,h₁,h₂,h₃,h₄⟩ := common_parameters (coeLM ℂ) e x a φ (sep e he) (sep x hx) ha hφ
  obtain ⟨S,hu,hs,hf',_⟩ := align_pair e x v a φ h pair h₁ h₂ h₃ h₄
  obtain ⟨U,rfl⟩ := hu
  obtain ⟨hq,hpow,hd⟩ := carry ht U hs hf'
  let A := (U : Op OneSpace) * T * ↑U⁻¹
  change det A x φ = det T e (functional hg hb) at hd
  have ne (w : ℂ) (hn : μ w ≠ 0) : w ≠ 0 := fun e => hn (e.symm ▸ hm.1)
  have test (w : ℂ) (hw : w ≠ 0) : w ∈ spectrum ℂ (A + φ.smulRight x) ↔ μ w ≠ 0 := by
    simpa only [one_smul,hd,sub_self,zero_add,one_mul,p.zeros w hw] using spectral_test A x φ hq hw 1
  obtain ⟨hc',hg'⟩ := Gauge.separate (Realization.clusters hq hd p.entire p.clusters)
  have hz := zero_at_all hq (zero_at_two (Gauge.separate hg').1)
  obtain ⟨hn,hi,hdens⟩ := tails_of_tests (carry_tests htest U) hf
  refine ⟨A,⟨hn,hi,hdens,hq,spectrum_base A hq,hz,
    fun i hi => (hpow i).trans ((hcoef i).trans (p.moments i hi)),
    (hpow _).trans extra,?_,fun w h =>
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


theorem empty_admissible : Divisor.Admissible (fun _ => 0) := by
  refine ⟨rfl,fun ε _ => ?_⟩
  simp

/-- The empty spectral prescription answers Question 2 for each fixed
nonzero pair of factors on the Lebesgue half-line. -/
theorem tcaciuc_two (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ) (hx : x ≠ 0) (hf : φ ≠ 0) :
    ∃ A : Op OneSpace, NoInvariant A ∧ Function.Injective A ∧ Pairing.NormTails A ∧
      spectralRadius ℂ A = 0 ∧ spectralRadius ℂ (A + φ.smulRight x) = 0 ∧
      spectrum ℂ A = {0} ∧ spectrum ℂ (A + φ.smulRight x) = {0} ∧
      Gauge.Conclusion (SimpleSet A x φ) Gauge.powers := by
  obtain ⟨A,h,hg⟩ := prescribe_one x φ hx hf empty_admissible 0 (fun _ => φ x)
    rfl (Gauge.auxiliary Gauge.powers) Gauge.powers
  have e : spectrum ℂ (A + φ.smulRight x) = {0} := by simpa using h.prescribed
  refine ⟨A,h.noInvariant,h.injective,h.tails,h.quasi,?_,h.base,e,hg⟩
  rw [spectralRadius_eq_of_unital,e]
  simp

/-- In particular the perturbation may be a nonzero rank-one projection.
There are no free parameters or model hypotheses in this statement. -/
theorem tcaciuc_projection :
    ∃ (A : Op OneSpace) (x : OneSpace) (φ : OneSpace →L[ℂ] ℂ), φ x = 1 ∧
      φ.smulRight x ≠ 0 ∧ φ.smulRight x * φ.smulRight x = φ.smulRight x ∧
      NoInvariant A ∧ Function.Injective A ∧ Pairing.NormTails A ∧
      spectralRadius ℂ A = 0 ∧ spectralRadius ℂ (A + φ.smulRight x) = 0 ∧
      spectrum ℂ A = {0} ∧ spectrum ℂ (A + φ.smulRight x) = {0} ∧
      Gauge.Conclusion (SimpleSet A x φ) Gauge.powers := by
  obtain ⟨T,x,g,M,hg,hb,_,_,_,_,_,h,hcoef⟩ :=
    canonical empty_admissible 0 (fun _ => 1) (Gauge.auxiliary Gauge.powers)
  let φ := functional hg hb
  have e : φ x = 1 := by
    have z := (hcoef 0).trans (h.moments 0 le_rfl)
    rw [pow_zero] at z
    exact z
  have hx : x ≠ 0 := by intro h;rw [h,map_zero] at e;exact zero_ne_one e
  have hf : φ ≠ 0 := by intro h;rw [h,zero_apply] at e;exact zero_ne_one e
  have ne : φ.smulRight x ≠ 0 := by
    intro h
    have z := DFunLike.congr_fun h x
    rw [smulRight_apply,e,one_smul,zero_apply] at z
    exact hx z
  obtain ⟨A,ha⟩ := tcaciuc_two x φ hx hf
  exact ⟨A,x,φ,e,ne,by rw [rank_multiplication,e,one_smul],ha⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
