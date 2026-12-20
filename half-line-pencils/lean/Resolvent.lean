module
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
@[expose] public section
/- Rank-one calculus adapted from Komorebi P., fully-symmetric, Circle, Moments, Series, Roots. -/
open Filter ContinuousLinearMap
open scoped Topology ENNReal
noncomputable section
namespace TQ
set_option maxHeartbeats 900000
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
open Metric

theorem hits_local {F : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (closedBall (0:ℂ) r)) (hz : F 0 = 0)
    (hb : ∀ z : ℂ, ‖z‖ = r → 2 * ‖c‖ < ‖F z‖) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ F z = c := by
  by_contra! hn
  let G := fun z => (F z - c)⁻¹
  have hG : DifferentiableOn ℂ G (closedBall (0:ℂ) r) := by
    intro z h
    exact ((hd z h).sub_const c).inv (sub_ne_zero.mpr (hn z (by simpa using h)))
  have h₀ : (0 : ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self hr.le
  have hf : DiffContOnCl ℂ G (closedBall (0:ℂ) r) := ⟨hG, by rw [isClosed_closedBall.closure_eq]; exact hG.continuousOn⟩
  obtain ⟨z,hz',hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall (x := (0:ℂ)) (r := r)) ⟨0,h₀⟩ hf
  rw [frontier_closedBall _ hr.ne'] at hz'
  have b := hb z (by simpa using hz')
  have hle := hmax (subset_closure h₀)
  change ‖(F 0 - c)⁻¹‖ ≤ ‖(F z - c)⁻¹‖ at hle
  rw [hz,zero_sub,norm_inv,norm_neg,norm_inv] at hle
  have hc : c ≠ 0 := fun e => hn 0 (by simpa using hr.le) (hz.trans e.symm)
  exact (one_div_lt_one_div_of_lt (norm_pos_iff.mpr hc)
    (show ‖c‖ < ‖F z-c‖ by linarith [norm_sub_norm_le (F z) c])).not_ge
      (by simpa only [one_div] using hle)

theorem hits_disk {F : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Differentiable ℂ F) (hz : F 0 = 0)
    (hb : ∀ z : ℂ, ‖z‖ = r → 2 * ‖c‖ < ‖F z‖) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ F z = c := by
  exact hits_local hr hd.differentiableOn hz hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem rank_one_unit (y : E) (φ : E →L[ℂ] ℂ) (s : ℂ) :
    IsUnit (1 - s • φ.smulRight y : Op E) ↔ s * φ y ≠ 1 := by
  constructor
  · rintro ⟨u,hu⟩ he
    have hy : (u : Op E) y = 0 := by
      rw [hu]
      change y - s • (φ y • y) = 0
      rw [smul_smul,he,one_smul,sub_self]
    have e : y = 0 := by
      have h : ((↑(u⁻¹) : Op E) * ↑u) y = 0 := by rw [mul_apply_eq_comp,hy,map_zero]
      simpa using h
    simp [e] at he
  · intro h
    let a := s / (1 - s * φ y)
    let M := φ.smulRight y
    have e : a - s - s*a*φ y = 0 := by
      unfold a
      field_simp [sub_ne_zero.mpr (Ne.symm h)]
      ring
    refine ⟨⟨1-s • M,1+a • M,?_,?_⟩,rfl⟩
    · ext x
      change (x + a • (φ x • y)) - s • (φ (x + a • (φ x • y)) • y) = x
      rw [smul_smul,map_add,map_smul,smul_eq_mul,smul_smul]
      rw [show s * (φ x + a * φ x * φ y) = a * φ x by linear_combination -φ x * e]
      abel
    · ext x
      change (x - s • (φ x • y)) + a • (φ (x - s • (φ x • y)) • y) = x
      rw [smul_smul,map_sub,map_smul,smul_eq_mul,smul_smul]
      rw [show a * (φ x - s * φ x * φ y) = s * φ x by linear_combination φ x * e]
      abel

theorem rank_one_spectrum (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s w : ℂ)
    (h : w ∉ spectrum ℂ A) :
    w ∈ spectrum ℂ (A + s • φ.smulRight x) ↔
    s * φ (resolvent A w x) = 1 := by
  let K := algebraMap ℂ (Op E) w - A
  have hm : w ∈ resolventSet ℂ A := by simpa [spectrum] using h
  have hk : IsUnit K := hm
  let y := resolvent A w x
  have hy : K y = x := by
    change (K * resolvent A w) x = x
    have e : K * resolvent A w = 1 := by rw [spectrum.resolvent_eq hm]; exact hk.mul_val_inv
    rw [e]
    rfl
  have he : algebraMap ℂ (Op E) w - (A + s • φ.smulRight x) =
      K * (1 - s • φ.smulRight y) := by
    rw [mul_sub,mul_one,← sub_sub]
    congr 1
    ext z
    change s • (φ z • x) = K (s • (φ z • y))
    rw [map_smul,map_smul,hy]
  change ¬IsUnit (algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)) ↔ _
  have cancel (L : Op E) : IsUnit (K * L) ↔ IsUnit L := by
    refine ⟨fun u => ?_,fun hL => hk.mul hL⟩
    have hL := ((hk.unit⁻¹).isUnit).mul u
    rw [← mul_assoc,show (↑(hk.unit⁻¹) : Op E) * K = 1 from hk.val_inv_mul,one_mul] at hL
    exact hL
  rw [he,cancel,rank_one_unit,not_not]

variable [CompleteSpace E]
def radius (P : Op E) : ℝ := (spectralRadius ℂ P).toReal

theorem power_upper (P : Op E) {r : ℝ} (h : radius P < r) :
    ∀ᶠ n : ℕ in atTop, ‖P^n‖ < r^n := by
  have hfin : spectralRadius ℂ P ≠ ∞ := ne_of_lt
    ((spectralRadius_le_nnnorm (𝕜 := ℂ) P).trans_lt (ENNReal.coe_lt_top))
  have hr := lt_of_le_of_lt (show 0 ≤ radius P from ENNReal.toReal_nonneg) h
  have hb : spectralRadius ℂ P < ENNReal.ofReal r := by
    simpa only [radius, ENNReal.ofReal_toReal hfin] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr h
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius P).eventually_lt_const hb,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hv := (ENNReal.ofReal_lt_ofReal_iff hr).mp hn
  rw [one_div] at hv
  have he := pow_lt_pow_left₀ hv (by positivity) hn0.ne'
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne'] at he

end TQ
namespace TQ
namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Op E) (x : E) (φ : E →L[ℂ] ℂ)

def F (z : ℂ) := φ ((z • Ring.inverse (1 - z • A)) x)

theorem outside (h : spectralRadius ℂ A = 0) {w : ℂ} (hw : w ≠ 0) :
    w ∈ resolventSet ℂ A := by
  apply spectrum.mem_resolventSet_of_spectralRadius_lt
  rw [h]
  exact ENNReal.coe_pos.mpr (nnnorm_pos.mpr hw)

theorem unit (h : spectralRadius ℂ A = 0) (z : ℂ) : IsUnit (1 - z • A) := by
  by_cases hz : z = 0
  · simp [hz]
  have e : 1 - z • A = algebraMap ℂ (Op E) z * (algebraMap ℂ (Op E) z⁻¹ - A) := by
    rw [mul_sub,← map_mul,mul_inv_cancel₀ hz,map_one,Algebra.algebraMap_eq_smul_one z,smul_mul_assoc,one_mul]
  rw [e]
  exact ((isUnit_iff_ne_zero.mpr hz).map _).mul (outside A h (inv_ne_zero hz))

theorem entire [CompleteSpace E] (h : spectralRadius ℂ A = 0) : Differentiable ℂ (F A x φ) := by
  have hd : Differentiable ℂ (fun z : ℂ => Ring.inverse (1 - z • A)) := by
    intro z
    have hg : DifferentiableAt ℂ (fun v : ℂ => 1 - v • A) z := by fun_prop
    exact hg.inverse (unit A h z)
  exact φ.differentiable.comp ((differentiable_id.smul hd).clm_apply (differentiable_const _))

theorem value (h : spectralRadius ℂ A = 0) {w : ℂ} (hw : w ≠ 0) :
    F A x φ w⁻¹ = φ (resolvent A w x) := by
  have hk := outside A h hw
  let K := algebraMap ℂ (Op E) w - A
  let B := 1 - w⁻¹ • A
  have eq : K * (w⁻¹ • Ring.inverse B) = 1 := by
    rw [mul_smul_comm,← smul_mul_assoc,show w⁻¹ • K = B by
      simp only [K,B,smul_sub,Algebra.algebraMap_eq_smul_one,smul_smul,inv_mul_cancel₀ hw,one_smul]]
    exact Ring.mul_inverse_cancel B (unit A h w⁻¹)
  have e := Ring.inverse_mul_cancel_left K (w⁻¹ • Ring.inverse B) hk
  rw [eq,mul_one] at e
  rw [F,← e]
  rfl

variable [CompleteSpace E]

theorem expansion (h : spectralRadius ℂ A = 0) (z : ℂ) :
    HasSum (fun k : ℕ => z^(k+1) * φ ((A^k) x)) (F A x φ z) := by
  let r := 1/(‖z‖+1)
  have hr : radius A < r := by simp [radius,h,r]; positivity
  have hz : ‖z‖*r < 1 := by
    rw [show ‖z‖*r = ‖z‖/(‖z‖+1) by dsimp [r]; ring]
    exact (div_lt_one (by positivity : 0 < ‖z‖+1)).mpr (by linarith)
  have su : Summable (fun k : ℕ => (z • A)^k) := by
    apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (show 0 ≤ ‖z‖*r by dsimp [r]; positivity) hz)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [power_upper A hr] with n hn
    rw [smul_pow,norm_smul,norm_pow,mul_pow]
    gcongr
  have eq := Ring.inverse_mul_cancel_left _ (unit A h z)
    (y := ∑' k : ℕ, (z • A)^k)
  rw [su.one_sub_mul_tsum_pow,mul_one] at eq
  have he := φ.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum (su.hasSum.const_smul z))
  rw [F,eq]
  simpa only [apply_apply,smul_pow,smul_apply,map_smul,smul_eq_mul,pow_succ',mul_assoc] using he

end Transform
end TQ

namespace TQ
namespace Transform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (h : spectralRadius ℂ A = 0)
include h

theorem roots {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    w ∈ spectrum ℂ (A + s • φ.smulRight x) ↔ s * F A x φ w⁻¹ = 1 := by
  rw [value A x φ h hw]
  exact rank_one_spectrum A x φ s w (by simpa [spectrum] using outside A h hw)

theorem eigen {w s : ℂ} (hw : w ≠ 0) (hm : w ∈ spectrum ℂ (A + s • φ.smulRight x)) :
    ∃ y : E, y ≠ 0 ∧ (A + s • φ.smulRight x) y = w • y := by
  have eq := (roots A x φ h hw s).mp hm
  rw [value A x φ h hw] at eq
  let K := algebraMap ℂ (Op E) w - A
  have hk : IsUnit K := outside A h hw
  let y := resolvent A w x
  have hK : K y = x := by
    change (K * resolvent A w) x = x
    rw [spectrum.resolvent_eq (outside A h hw),show K * ↑hk.unit⁻¹ = 1 from hk.mul_val_inv]
    rfl
  refine ⟨y,fun e => ?_,?_⟩
  · change s * φ y = 1 at eq
    simp [e] at eq
  · change A y + s • (φ y • x) = w • y
    change w • y - A y = x at hK
    rw [smul_smul,show s * φ y = 1 from eq,one_smul,← hK]
    abel

end Transform
end TQ
