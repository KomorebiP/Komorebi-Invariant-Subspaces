module
public import StepDensity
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
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


def edge (n i : ℕ) := (label r p n i:ℝ) / 2^n

def values (n : ℕ) (g : ℝ → ℂ) : Space :=
  part (widthAt r p n) (fun i => g (edge r p n i)) 0

def approxAt (n : ℕ) (g : ℝ → ℂ) : spanSteps r p :=
  ⟨stepFunction r p n (values r p n g), n, values r p n g, fun _ hi =>
    ite_eq_right (not_lt_of_ge hi),rfl⟩

theorem sample_value (n : ℕ) (g : ℝ → ℂ) {i : ℕ} (hi : i < widthAt r p n)
    {t : ℝ} (ht : t ∈ tile r p n i) :
    (approxAt r p n g).val t = g (edge r p n i) ∧
      edge r p n i ≤ t ∧ t < edge r p n i + (1/2:ℝ)^n := by
  change stepFunction r p n (values r p n g) t = _ ∧ _
  rw [step_value r p n _ hi ht,values,part_at,ite_eq_left hi,zero_mul,zero_add]
  rw [tile,interval] at ht
  exact ⟨rfl,ht.1,by rw [edge,div_pow,one_pow,← add_div];exact ht.2⟩

theorem approximate_compact {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (hc : Continuous g) (hi : Integrable g half) (hε : 0 < ε) :
    ∃ x : spanSteps r p, ‖hi.toL1 g - intoOne r p x‖ ≤ ε := by
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport g) from hg).bddAbove
  let R := |b|+2
  have hr : 0 < R := by unfold R; positivity
  have hb' : b+1 < R := by unfold R;linarith [le_abs_self b]
  have hz {t : ℝ} (h : b < t) : g t = 0 := by
    by_contra he
    exact h.not_ge (hb (subset_tsupport g he))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (hg.uniformContinuous_of_continuous hc)
    (ε/R) (by positivity)
  obtain ⟨n,hs,hsmall⟩ := ((exhaust r p hr.le).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const hδ)).exists
  let x := approxAt r p n g
  have inside {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) R) : ‖g t - x.val t‖ ≤ ε/R := by
    obtain ⟨j,⟨hj,hm⟩,_⟩ := hs
    have hu : R ∈ ⋃ i < widthAt r p n, tile r p n i :=
      Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hm⟩⟩
    rw [partition] at hu
    have hv : t ∈ ⋃ i < widthAt r p n, tile r p n i := by
      rw [partition]
      exact ⟨ht.1,ht.2.trans hu.2⟩
    simp only [Set.mem_iUnion] at hv
    obtain ⟨i,hil,him⟩ := hv
    obtain ⟨e,h₁,h₂⟩ := sample_value r p n g hil him
    unfold x
    rw [e,← dist_eq_norm]
    exact (hd (show dist t (edge r p n i) < δ from by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁)];linarith)).le
  have outside {t : ℝ} (ht : R ≤ t) : g t = x.val t := by
    rw [hz (by linarith)]
    by_cases h : ∃ i < widthAt r p n, t ∈ tile r p n i
    · obtain ⟨i,hil,him⟩ := h
      obtain ⟨e,_,h₂⟩ := sample_value r p n g hil him
      have hl : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (e.trans (hz (by linarith))).symm
    push Not at h
    exact (off_step r p n (values r p n g) h).symm
  refine ⟨x,?_⟩
  change ‖hi.toL1 g - (in_one r p x).toL1 x.val‖ ≤ _
  rw [← Integrable.toL1_sub,lnorm,half,← integral_indicator measurableSet_Ici]
  have e : (Set.Ici (0:ℝ)).indicator (fun t => ‖(g - x.val) t‖) =
      (Set.Ico (0:ℝ) R).indicator (fun t => ‖g t - x.val t‖) := by
    funext t
    rcases lt_or_ge t 0 with h|h
    · simp [h.not_ge]
    rcases lt_or_ge t R with k|k
    · simp [h,k]
    simp [h,k.not_gt,outside k]
  rw [e,integral_indicator measurableSet_Ico]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ico];exact ENNReal.ofReal_lt_top)
    (fun t ht => by rw [norm_norm];exact inside ht)).trans ?_
  rw [Real.volume_real_Ico_of_le hr.le,sub_zero,div_mul_cancel₀ _ hr.ne']

theorem dense_steps : DenseRange (intoOne r p) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf : Integrable f half := L1.integrable_coeFn f
  obtain ⟨g,hg,he,hc,hi⟩ := compact_approx hf (show 0 < ε/3 by positivity)
  obtain ⟨x,hx⟩ := approximate_compact r p hg hc hi (show 0 < ε/3 by positivity)
  refine ⟨_,⟨x,rfl⟩,?_⟩
  have e : ‖f - hi.toL1 g‖ ≤ ε/3 := by
    have h : ‖hf.toL1 f - hi.toL1 g‖ ≤ ε/3 := by
      rw [← Integrable.toL1_sub,lnorm]
      exact he
    simpa only [Integrable.toL1_coeFn] using h
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (hi.toL1 g) _).trans_lt (by linarith)

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
