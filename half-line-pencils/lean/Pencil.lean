module
public import Branches
public import Spectral
@[expose] public section
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

theorem spectrum_base (A : Op E) (ha : spectralRadius ℂ A = 0) :
    spectrum ℂ A = {0} := by
  have sub : ∀ w ∈ spectrum ℂ A, w = 0 := by
    intro w hw
    by_contra hw'
    exact hw (Transform.outside A ha hw')
  obtain ⟨w,hw⟩ := spectrum.nonempty A
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨(sub w hw) ▸ hw,sub⟩

theorem persists (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ)
    (ha : spectralRadius ℂ A = 0) (hi : Function.Injective A) :
    0 ∈ spectrum ℂ (A + s • φ.smulRight x) := by
  let B := A + s • φ.smulRight x
  by_contra hb
  have aux := (rank_one_spectrum B x φ (-s) 0 hb).mp (by
    simp [B,spectrum_base A ha])
  let y := resolvent B (0:ℂ) x
  have hy : -s * φ y = 1 := aux
  have hm : (0:ℂ) ∈ resolventSet ℂ B := by simpa [spectrum] using hb
  have hu : IsUnit (algebraMap ℂ (Op E) 0 - B) := hm
  have he : (algebraMap ℂ (Op E) 0 - B) * resolvent B (0:ℂ) = 1 := by
    rw [spectrum.resolvent_eq hm]
    exact hu.mul_val_inv
  have hx : (algebraMap ℂ (Op E) 0 - B) y = x := by
    change ((algebraMap ℂ (Op E) 0 - B) * resolvent B (0:ℂ)) x = _
    rw [he]
    rfl
  rw [map_zero,zero_sub,neg_apply] at hx
  change -(A y + s • (φ y • x)) = x at hx
  have hsy : s * φ y = -1 := by linear_combination -hy
  rw [smul_smul,hsy,neg_one_smul,neg_add_rev,neg_neg] at hx
  have hz : y = 0 := hi (by rw [map_zero]; exact neg_eq_zero.mp (add_eq_left.mp hx))
  simp [hz] at hy

theorem prescribe {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (ht : Tested A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ‖A^k‖ ≤ ε^k) :
    NoInvariant A ∧ spectrum ℂ A = {0} ∧
    spectrum ℂ (A + φ.smulRight x) = insert 0 {w : ℂ | w ≠ 0 ∧ Ω w⁻¹ = 0} ∧
    Eigenvalues (A + φ.smulRight x) = {w : ℂ | w ≠ 0 ∧ Ω w⁻¹ = 0} := by
  have ha := small_powers A h
  obtain ⟨g,_,_,_,hg⟩ := limiting_det d ha
  have test (w : ℂ) (hw : w ≠ 0) :
      w ∈ spectrum ℂ (A + φ.smulRight x) ↔ Ω w⁻¹ = 0 := by
    simpa [hg, Complex.exp_ne_zero] using spectral_test A x φ ha hw 1
  refine ⟨ht.cyclic.1,spectrum_base A ha,?_,?_⟩
  · ext w
    by_cases hw : w = 0
    · subst w
      simpa using persists A x φ 1 ha ht.cyclic.2.1
    · simp [hw,test w hw]
  · ext w
    constructor
    · rintro ⟨hw,y,hy,he⟩
      refine ⟨hw,(test w hw).mp ?_⟩
      intro hu
      let K := algebraMap ℂ (Op E) w - (A + φ.smulRight x)
      have hk : IsUnit K := hu
      have hz : K y = 0 := by
        change w • y - (A + φ.smulRight x) y = 0
        rw [he,sub_self]
      apply hy
      have e : ((↑(hk.unit⁻¹) : Op E) * K) y = 0 := by rw [mul_apply_eq_comp,hz,map_zero]
      rw [hk.val_inv_mul] at e
      exact e
    · rintro ⟨hw,hg⟩
      exact ⟨hw,by simpa using Transform.eigen A x φ ha hw (s := 1) (by simpa using (test w hw).mpr hg)⟩

theorem exceptional {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (d : Data A x φ (fun _ => 1)) (ht : Tested A) (hx : x ≠ 0) (hf : φ ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ‖A^k‖ ≤ ε^k) :
    NoInvariant A ∧ φ.smulRight x ≠ 0 ∧ spectrum ℂ A = {0} ∧
    spectrum ℂ (A + φ.smulRight x) = {0} ∧
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Set.Infinite (Eigenvalues (A + s • φ.smulRight x)) := by
  have ha := small_powers A h
  obtain ⟨g,_,_,surj,hg⟩ := limiting_det d ha
  simp only [one_mul] at hg
  refine ⟨ht.cyclic.1,?_,spectrum_base A ha,collapse A x φ ha ?_,all_other A x φ ha g surj hg⟩
  · intro eq
    apply hf
    ext y
    have hz : φ y • x = 0 := by change (φ.smulRight x) y = 0; rw [eq,zero_apply]
    exact (smul_eq_zero.mp hz).resolve_right hx
  · intro z
    rw [hg]
    exact Complex.exp_ne_zero _
end TQ
end
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Metric

theorem affine_cover {F : ℂ → ℂ} {a y : ℂ} (ha : 0 < ‖a‖)
    (hd : DifferentiableOn ℂ F (closedBall (0:ℂ) (1/2)))
    (h : ∀ t : ℂ, ‖t‖ ≤ 1/2 → ‖F t - a*(1+t)‖ ≤ ‖a‖/32)
    (hy : ‖y-a‖ ≤ ‖a‖/8) : ∃ t : ℂ, ‖t‖ ≤ 1/2 ∧ F t = y := by
  have h0 : ‖F 0 - a‖ ≤ ‖a‖/32 := by simpa using h 0 (by simp)
  have small : ‖y - F 0‖ ≤ ‖a‖/8 + ‖a‖/32 := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le_of_le hy h0
  obtain ⟨t,ht,he⟩ := hits_local (F := fun t => F t - F 0) (c := y-F 0)
    (r := 1/2) (by norm_num) (hd.sub_const _) (sub_self _) (by
      intro t ht
      have e := norm_sub_le_of_le (h t ht.le) h0
      rw [show F t - a*(1+t) - (F 0 - a) = F t - F 0 - a*t by ring,norm_sub_rev] at e
      have b := norm_sub_norm_le (a*t) (F t - F 0)
      rw [norm_mul,ht] at b
      linarith)
  exact ⟨t,ht,sub_left_inj.mp he⟩

def period : ℂ := 2 * Real.pi * Complex.I

theorem many_in_patch {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (ha : spectralRadius ℂ A = 0) (U : Set ℂ) (z H : ℂ → ℂ) (m q : ℕ)
    (hp : 0 < ‖(m:ℂ) * period‖)
    (hd : DifferentiableOn ℂ H (closedBall (0:ℂ) (1/2)))
    (h : ∀ t : ℂ, ‖t‖ ≤ 1/2 →
      ‖H t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/32)
    (hz : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U ∧ det A x φ (z t) = Complex.exp (H t))
    (hi : Set.InjOn z (closedBall (0:ℂ) (1/2)))
    (s : ℂ) (hs : s ≠ 0) (hne : s ≠ 1)
    (hq : ‖Complex.log ((s-1)/s)‖ + (q:ℝ)*‖period‖ ≤ ‖(m:ℂ)*period‖/8) :
    ∃ f : Fin q → ℂ, Function.Injective f ∧
      ∀ k, f k ∈ U ∩ Eigenvalues (A + s • φ.smulRight x) := by
  let w := (s-1)/s
  have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hs
  let y := fun k : Fin q => Complex.log w + (k.val:ℂ) * period + (m:ℂ)*period
  have hit (k : Fin q) : ∃ t : ℂ, ‖t‖ ≤ 1/2 ∧ H t = y k := by
    apply affine_cover hp hd h
    dsimp [y]
    rw [add_sub_cancel_right]
    refine (norm_add_le _ _).trans (le_trans ?_ hq)
    rw [norm_mul, Complex.norm_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (norm_nonneg _))
  choose t ht he using hit
  refine ⟨fun k => (z (t k))⁻¹,?_,?_⟩
  · intro i j hij
    have eq := hi (show t i ∈ closedBall (0:ℂ) (1/2) by simpa using ht i)
      (show t j ∈ closedBall (0:ℂ) (1/2) by simpa using ht j) (inv_injective hij)
    have heq := (he i).symm.trans ((congrArg H eq).trans (he j))
    have hn := (mul_ne_zero_iff.mp (norm_pos_iff.mp hp)).2
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ hn (add_left_cancel (add_right_cancel heq))
  · intro k
    obtain ⟨hu,hd'⟩ := hz _ (ht k)
    have hw' : det A x φ (z (t k)) = (s-1)/s := by
      rw [hd',he]
      simp [y,period,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log hw,w]
    have hn : z (t k) ≠ 0 := by
      intro eq
      rw [eq] at hw'
      simp [det,Transform.F] at hw'
      have ee := (eq_div_iff hs).mp hw'
      apply one_ne_zero (α := ℂ)
      linear_combination ee
    refine ⟨hu, inv_ne_zero hn, Transform.eigen A x φ ha (inv_ne_zero hn) ?_⟩
    rw [spectral_test A x φ ha (inv_ne_zero hn),inv_inv,hw']
    field_simp
    ring
end TQ
end
open Filter ContinuousLinearMap
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Geometric multiplicity one, and the algebraic test excluding a length-two chain. -/
theorem jordan_test (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s w : ℂ)
    (hw : w ∈ resolventSet ℂ A)
    (hm : w ∈ spectrum ℂ (A + s • φ.smulRight x)) :
    let R := resolvent A w
    let L := algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)
    R x ≠ 0 ∧ L (R x) = 0 ∧
    (∀ v : E, L v = 0 → ∃ c : ℂ, v = c • R x) ∧
    (φ (R (R x)) ≠ 0 → ∀ v : E, L (L v) = 0 → L v = 0) := by
  let R := resolvent A w
  let K := algebraMap ℂ (Op E) w - A
  let L := algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)
  have u : IsUnit K := hw
  have er : R * K = 1 := by unfold R; rw [spectrum.resolvent_eq hw]; exact u.val_inv_mul
  have el : K * R = 1 := by unfold R; rw [spectrum.resolvent_eq hw]; exact u.mul_val_inv
  have eq : s * φ (R x) = 1 := (rank_one_spectrum A x φ s w
    (by simpa [spectrum] using hw)).mp hm
  have act (v : E) : L v = K v - (s * φ v) • x := by
    unfold L K
    rw [← sub_sub,sub_apply,smul_apply,smulRight_apply,smul_smul]
  have rq (v : E) : R (L v) = v - (s * φ v) • R x := by
    rw [act,map_sub,map_smul]
    rw [show R (K v) = v by change (R*K) v = v; rw [er]; rfl]
  have line (v : E) (h : L v = 0) : ∃ c : ℂ, v = c • R x := by
    have e := rq v
    rw [h,map_zero] at e
    exact ⟨_,sub_eq_zero.mp e.symm⟩
  refine ⟨?_,?_,line,?_⟩
  · intro h
    change R x = 0 at h
    simp [h] at eq
  · change L (R x) = 0
    rw [act,eq,one_smul,show K (R x) = x by change (K*R) x = x; rw [el]; rfl,sub_self]
  · intro h v h2
    obtain ⟨c,hc⟩ := line (L v) h2
    have h3 := congrArg φ (rq v)
    rw [hc,map_smul,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul] at h3
    have h4 : c * φ (R (R x)) = 0 := by linear_combination h3 - φ v * eq
    have hc0 := (mul_eq_zero.mp h4).resolve_right h
    change L v = 0
    rw [hc,hc0,zero_smul]
end TQ
end
