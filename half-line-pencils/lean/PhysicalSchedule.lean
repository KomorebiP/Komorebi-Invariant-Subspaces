module
public import CoordinatesIdentity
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


structure Choice where
  ξ : ℝ
  positive : 0 < ξ
  tail : ℝ
  pos : 0 < tail
  minCut : ℕ
  retain : ℕ
  ceiling : Cut → ℝ
  cap : ∀ c, 0 < ceiling c

/-- Each transition retains the old cut, both changes of basis,
the actual row and both operator comparisons. -/
structure Link (s : Choice) (o next : Old Ω) where
  c : Cut
  large : s.minCut ≤ c.m
  mult : ∃ n, c.m = o.p*(n+1)
  oldP : c.P = o.P
  oldU : c.U = o.U
  masses : c.massAt = mass o.l o.p 0
  L : ℕ
  H : ℕ
  σ : ℕ → ℂ
  β : ℝ
  hβ : 0 < β
  τ : ℝ
  diag : Diagonal (β/32) τ L H σ
  C : ℝ
  hC : 1 ≤ C
  w : ℕ → ℝ
  J : ℕ
  high : H ≤ J
  ρ : ℝ
  hρ : 0 < ρ
  small : ρ < s.ξ/4
  η : ℝ
  hη : 0 < η
  limited : η < s.ceiling c
  d : ℕ
  saved : s.retain+1+maxOrder (coupling H β σ) H < d
  step : Physical o L H σ J w β (min s.tail 1) C s.ξ c ρ hρ η d H
  first : First step
  second : Second step
  same : next = nextModel step hC hη

def physicalStages (hΩ : Differentiable ℂ Ω) (plan : ℕ → Old Ω → Choice) :
    Schedule.Extension (Old Ω) where
  p o := o.u
  live _ _ := True
  link n o next := Nonempty (Link (plan n o) o next)
  extend := by
    intro n o _ R hR
    let s := plan n o
    obtain ⟨β,τ,hβ,_,late⟩ := stage_estimates hΩ o s.positive s.pos s.retain
    obtain ⟨l,H,σ,C,diag,hC,w,_,_,_,ready⟩ := late.exists
    obtain ⟨J,hJ,more⟩ := ready.exists
    have hH : 0 < H := by have := diag.length;omega
    let q := kernelPoly (coupling H β σ) H
    have hs := kernel_slice (at_zero H β σ) hH
    obtain ⟨hz,hne,hj⟩ := bump_inputs (constant_zero _ _)
      (Bands.slice hβ hs).1 ((kernel_length _ _).trans hJ)
    obtain ⟨ρ,hρ,hξ,hr,cuts⟩ := more R hR
    obtain ⟨k,hk,c,hm,hP,hU,he,aux⟩ := ((eventually_ge_atTop s.minCut).and cuts).exists
    obtain ⟨η,hη,hη₀,_,last⟩ := aux (s.ceiling c) (s.cap c)
    refine ⟨η,ρ,(xi q J).coeff,(xi q J).natDegree,by exact_mod_cast hη.ne',
      by exact_mod_cast hρ.ne',by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ],
      hz,hne,hj,?_⟩
    filter_upwards [last] with d hd
    obtain ⟨_,saved,go⟩ := hd
    obtain ⟨P,first,second⟩ := go H le_rfl
    have hl : s.minCut ≤ c.m := by
      rw [hm]
      exact (hk.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ o.hp)
    exact ⟨nextModel P hC hη,trivial,
      ⟨⟨c,hl,⟨k,hm⟩,hP,hU,he,l,H,σ,β,hβ,_,diag,C,hC,w,J,hJ,ρ,hρ,hξ,η,hη,hη₀,
        d,saved,P,first,second,rfl⟩⟩,P.data.polynomial⟩

end Block
end Krylov
end TQ.Bands
end
