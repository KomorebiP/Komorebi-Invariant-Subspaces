module
public import CutLimit
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Shift MatchSpace Orbit

/-- The cut data required of the preceding block model. Its scalar
identity is given coefficient by coefficient for the negative determinant. -/
structure Old (Ω : ℂ → ℂ) where
  u : ℂ[X]
  P : Rows
  U : Rows
  ψ : Functional
  p : ℕ
  hp : 0 < p
  l : ℕ → ℝ
  pos : ∀ i, 0 < l i
  zero : Tendsto l atTop (𝓝 0)
  coeff : ∀ i, ψ ((mass l p 0 i:ℂ) • columnVec P i) = coeffAt (negDet Ω u) (i+1)
  cuts : ∀ᶠ n in atTop,
    ∃ c : Cut, c.m = p*(n+1) ∧ c.massAt = mass l p 0 ∧ c.P = P ∧ c.U = U

variable {Ω : ℂ → ℂ} {a d J : ℕ} {p : Two} {η ρ β κ ξ : ℝ} {w : ℕ → ℝ}

/-- A certificate of one interpolation step. It records the actual old
cut, the polynomial and new determinant, the adjusted rows and the
operator realizing the moments. It does not assert that the block
operator already satisfies all the endpoint estimates of Lemma 4.1. -/
structure Result (Ω : ℂ → ℂ) (o : Old Ω) (p : Two) (a J : ℕ) (w : ℕ → ℝ)
    (β κ ξ : ℝ) (c : Cut) (ρ : ℝ) (hρ : 0 < ρ) (η : ℝ) (d start : ℕ) where
  larger : c.m < d
  degree : a < d
  prev : ∀ x : Space, chi (c.basis hρ) (negDet Ω o.u) c.m x =
    o.ψ (Cut.project (c.basis hρ) c.m x)
  close : ‖chi (c.basis hρ) (negDet Ω o.u) d - chi (c.basis hρ) (negDet Ω o.u) c.m‖ < ξ
  head : ∀ (x : Space) (i : ℕ), (c.basis hρ).step c.m x i =
    if i < c.m then model o.P o.U o.l o.p x i else 0
  rows : ∀ n i, ∑ j ∈ Finset.range n, ‖c.change hρ d (atom j) i‖ ≤ ρ
  cols : ∀ n j, ∑ i ∈ Finset.range n, ‖c.change hρ d (atom j) i‖ ≤ ρ
  data : Interpolation (c.basis hρ) (negDet Ω o.u) (xi p J) a d η ρ β κ w start
  keep : ∀ i, i+a < d →
    coeffAt (negDet Ω (update o.u (xi p J) a d η ρ)) i = coeffAt (negDet Ω o.u) i
  polynomial : ∀ z, (update o.u (xi p J) a d η ρ).eval z =
    o.u.eval z + Placement.bump (Placement.polys (xi p J).coeff) (xi p J).natDegree η ρ d z
  power : ∀ (V : Blocks ≃ₗ[ℂ] Blocks) (x : Blocks), (∀ j, ∀ k ≥ d, x j k = 0) →
    (conjugated V (c.basis hρ) (amp η ρ d) data.u d ^ d) (V x) =
      (amp η ρ d : ℂ) • V (blockMove data.u x)
  realize : ∀ (V : Blocks ≃ₗ[ℂ] Blocks) (i : ℕ),
    let S := conjugated V (c.basis hρ) (amp η ρ d) data.u d
    let x := V (slot 0 ((c.basis hρ).x 0))
    HasSum (fun j => data.g j (V.symm ((S^i) x) j))
      (coeffAt (negDet Ω (update o.u (xi p J) a d η ρ)) (i+1))

/-- A common choice of all scalar parameters and all sufficiently
large cuts and block lengths. The choice of η may depend on the cut
and on an additional positive upper bound, but never on d. -/
theorem interpolate_step (hΩ : Differentiable ℂ Ω) (o : Old Ω)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hJ : p.natDegree ≤ J)
    (hβ : 0 < β) (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    {h : ℕ} (hs : ∀ v, fibre p 0 v = (((β/32:ℝ):ℂ)*v)^h / 2)
    (hk : 0 < κ) (hx : 0 < ξ) (R : ℝ) (hR : 0 < R) :
    (xi p J).coeff 0 = 0 ∧ (xi p J).coeff (xi p J).natDegree ≠ 0 ∧
    0 < (xi p J).natDegree ∧
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < 1 ∧ ρ < ξ ∧ ρ*R < 1 ∧
      ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧ c.P = o.P ∧ c.U = o.U ∧
        c.massAt = mass o.l o.p 0 ∧
        ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
          ∀ᶠ d in atTop, ∀ start, Nonempty (Result Ω o p a J w β κ ξ c ρ hρ η d start) := by
  obtain ⟨zero,ne,pos⟩ := bump_inputs hz (slice hβ hs).1 hJ
  obtain ⟨r,hr,aux⟩ := interpolate (negDet_entire hΩ o.u) hp hz hβ hw ev hs
  obtain ⟨ρ,hρ,lt⟩ := exists_between (show 0 < min (min 1 ξ) (min (1/R) (r/2)) by positivity)
  obtain ⟨h1,ht⟩ := lt_min_iff.mp (lt_min_iff.mp lt).1
  obtain ⟨hl,hb⟩ := lt_min_iff.mp (lt_min_iff.mp lt).2
  refine ⟨zero,ne,pos,ρ,hρ,h1,ht,(lt_div_iff₀ hR).mp hl,?_⟩
  filter_upwards [o.cuts,Cut.cut_limit o.hp o.pos o.zero hρ h1.le o.P o.U o.ψ o.coeff hx]
    with n hn small
  obtain ⟨c,hm,he,hP,hU⟩ := hn
  refine ⟨c,hm,hP,hU,he,?_⟩
  intro η₀ h₀
  obtain ⟨η,hη,hη₀,hq,late⟩ := aux ρ hρ hb.le c κ η₀ hk h₀
  refine ⟨η,hη,hη₀,hq,?_⟩
  filter_upwards [late] with d hd start
  obtain ⟨ha,hc,more⟩ := hd
  obtain ⟨I⟩ := more J start
  change Interpolation (c.basis hρ) (negDet Ω o.u) (xi p J) a d η ρ β κ w start at I
  refine ⟨⟨hc,ha,c.old_cut hρ o.ψ ?_,small c hm he hP hU d hc.le,
    ?_,c.row_change hρ hc,c.col_change hρ hc,I,
    (update_moments hΩ o.u hp ha η ρ J).1,
    update_eq o.u (xi_graded hp J) ha η ρ,?_,?_⟩⟩
  · rw [he,hP]
    exact o.coeff
  · intro x i
    rw [c.compression hρ he,Cut.old,hP,hU]
  · exact fun V => conjugated_shift (amp η ρ d) I.u V c hρ (c.factor_pos hρ) hc.le
  · intro V i
    rw [update_det Ω o.u (xi_graded hp J) ha]
    exact I.realizes (by omega) V i

end Bands
end TQ
end
