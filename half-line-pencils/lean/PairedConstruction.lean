module
public import CommonAlignment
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
open MeasureTheory Placement Realization

/-- Both limits come from a single sequence of cuts. The units implement the
same change of variables on both endpoints, with the inverse transpose on the right. -/
def BuiltPair (A B : Op OneSpace) : Prop :=
  ∃ (Ω : ℂ → ℂ) (hΩ : Differentiable ℂ Ω) (req : Requests) (N : ℕ)
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)
    (T R : Op OneSpace) (U V : (Op OneSpace)ˣ),
      0 ∈ (r.a 0).state.family ∧ Tendsto (direct r p) atTop (𝓝 T) ∧
      Tendsto (reverseOp r p) atTop (𝓝 R) ∧ CoreUnits U V ∧
      A = (U : Op OneSpace) * T * ↑U⁻¹ ∧ B = (↑V⁻¹ : Op OneSpace) * R * ↑V

theorem BuiltPair.properties {A B : Op OneSpace} (h : BuiltPair A B) :
    Compatible A B ∧ Compatible B A ∧ Pairing.Separates dualPair A ∧
    Pairing.Separates dualPair B ∧ spectralRadius ℂ A = 0 ∧ spectralRadius ℂ B = 0 := by
  obtain ⟨_,_,_,_,r,p,T,R,U,V,hz,ht,hr,hu,rfl,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := transpose_limits r p ht hr
  obtain ⟨T',R',ht',hr',ha,hb⟩ := quasi_endpoints r p
  have e := tendsto_nhds_unique ht' ht
  have f := tendsto_nhds_unique hr' hr
  subst T' R'
  have quasi (W : (Op OneSpace)ˣ) {S : Op OneSpace} (hs : spectralRadius ℂ S = 0) :
      spectralRadius ℂ ((W : Op OneSpace) * S * ↑W⁻¹) = 0 := by
    unfold spectralRadius
    rw [quasispectrum_eq_spectrum_union_zero,spectrum.units_conjugate,
      ← quasispectrum_eq_spectrum_union_zero]
    exact hs
  exact ⟨(hu.left.mul h₁).mul hu.leftInv,(hu.rightInv.mul h₂).mul hu.right,
    carry_tests (all_tests r p hz ht) U,carry_tests (reverse_tests r p hz hr) V⁻¹,
    quasi U ha,quasi V⁻¹ hb⟩

theorem paired_construction (x g₀ : Core) (hx : vec x ≠ 0) (hf : form g₀ ≠ 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = form g₀ (vec x))
    (req : Requests) :
    ∃ A B : Op OneSpace, BuiltPair A B ∧
      Scalar.Prescription μ K c req (det A (vec x) (form g₀)) ∧
      ∀ k, form g₀ ((A^k) (vec x)) =
        Jet.coeffAt (fun z => 1-det A (vec x) (form g₀) z) (k+1) := by
  obtain ⟨Ω,hΩ,h0,hd⟩ := Divisor.realize hm
  obtain ⟨r,p,g,hzero,hs,_,_,hn,_,hg,_,hb,_,_,hlim,_⟩ := integral_run K hΩ h0 req c
  have zero : (r.a 0).state.o.u.eval 0 = 0 := by rw [hs,seed_zero h0]
  let d := assembled r p zero (fun n => (hn n).1)
  let _ : Nontrivial Space := ⟨atom 0,0,by
    intro h
    have e := DFunLike.congr_fun h 0
    change spike 0 0 = 0 at e
    simp [spike] at e⟩
  obtain ⟨T,φ,D,ht,hφ,ha,hm',hu,hr⟩ := d.realize
  have eq : φ = functional hg hb := tendsto_nhds_unique hφ (row_limit r p hg hb hlim)
  subst φ
  let a : Core := ⟨((show Integrable g half from hg.restrict).toL1 g,functional hg hb),
    (graph_iff r p _ _).mpr (rep_integral r p hg hb (show Integrable g half from hg.restrict).coeFn_toL1)⟩
  let e := coreStep r p (startStep r p)
  have sc : Scalar.Prescription μ K c req (det T (vec e) (form a)) ∧
      ∀ k, form a ((T^k) (vec e)) =
        Jet.coeffAt (fun z => 1-det T (vec e) (form a) z) (k+1) := by
    apply Reduction.scalar hd hΩ h0 D ha
    · intro i hi
      apply fixed_moment D
      rw [hm']
      exact Eventually.of_forall fun n => (hn n).2.1 i hi
    · apply fixed_moment D
      rw [hm']
      exact Eventually.of_forall fun n => (hn n).2.2
    · intro i
      rw [hu,hr]
      exact r.supply i
  have extra : form a ((T^(K+1)) (vec e)) = 1 := (sc.2 _).trans sc.1.extra
  have he : vec e ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at extra
    exact zero_ne_one extra
  have hnz : form a ≠ 0 := by
    intro h
    rw [h] at extra
    exact zero_ne_one extra
  have pair : form a (vec e) = form g₀ (vec x) := by
    have h := (sc.2 0).trans ((sc.1.moments 0 (Nat.zero_le _)).trans hc)
    rw [pow_zero] at h
    exact h
  obtain ⟨U,V,hunits,hu,hrow⟩ := align_core r p e x a g₀ he hx hnz hf pair
  obtain ⟨R,hr'⟩ := (show ∃ R, Tendsto (reverseOp r p) atTop (𝓝 R) by
    obtain ⟨_,R,_,h,_⟩ := quasi_endpoints r p
    exact ⟨R,h⟩)
  obtain ⟨_,hpow,hdet⟩ := carry ha U hu hrow
  refine ⟨_,_,⟨Ω,hΩ,req,_,r,p,T,R,U,V,hzero,ht,hr',hunits,rfl,rfl⟩,?_,?_⟩
  · rw [hdet]
    exact sc.1
  · intro k
    rw [hpow,hdet]
    exact sc.2 k

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
