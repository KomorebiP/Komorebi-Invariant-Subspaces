module
public import BlockAction
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


open Shift
open scoped Polynomial

variable {w : Shift.Space} {x : ℕ → ℂ} {C : ℝ} {l a : ℕ → ℝ} {p s t : ℕ}
  {T : Op (Ambient w)} {b : ℝ}

/-- A full column calculation. Here t allows an initial delay in the
orbit. In particular t = p works for data outside the completion. -/
theorem Action.annihilator (ht : Action l p T) (hl : ∀ i, 0 < l i)
    (h : Bound w x C) (hs : x s ≠ 0) (hz : ∀ i < s, x i = 0)
    (lim : Tendsto (fun m => (T^t) (trunc w x m)) atTop (𝓝 ((T^t) (vector h))))
    (φ : Ambient w →L[ℂ] ℂ) (hφ : ∀ n ≥ t, φ ((T^n) (vector h)) = 0) :
    Kills (kernel l p s) (fun k => x (s+k) / x s) (fun i => φ (unit w (s+i))) t := by
  intro n hn
  let c : ℂ := x s * ((mass l p s n / mass l p s 0 : ℝ) : ℂ)
  have pos (i) : (mass l p s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pre_pos hl _ _ _).ne'
  have hc : c ≠ 0 := mul_ne_zero hs (Complex.ofReal_ne_zero.mpr
    (div_pos (pre_pos hl _ _ _) (pre_pos hl _ _ _)).ne')
  let z := fun k => (kernel l p s n k : ℂ) * (x (s+k)/x s) * φ (unit w (s+(n+k)))
  have col (k) : φ ((T^n) (x (s+k) • unit w (s+k))) / c = z k := by
    rw [map_smul,ht.power hl,map_smul,map_smul]
    have e : mass l p (s+k) n = mass l p s (n+k) := by
      simp only [mass]; rw [Nat.add_assoc,Nat.add_comm k n]
    have f : mass l p (s+k) 0 = mass l p s k := by simp [mass]
    simp only [z,c,smul_eq_mul,e,f,kernel,Complex.ofReal_div,Complex.ofReal_mul,
      show s+k+n = s+(n+k) by omega]
    have p0 := pos 0
    have pn := pos n
    have pk := pos k
    field_simp
  have z0 : z 0 = φ (unit w (s+n)) := by
    have kn : kernel l p s n 0 = 1 := by
      simp only [kernel,Nat.add_zero]
      exact div_self (mul_pos (pre_pos hl _ _ _) (pre_pos hl _ _ _)).ne'
    simp [z,kn,div_self hs]
  have eq (m : ℕ) :
      φ ((T^n) (trunc w x (s+(m+1)))) / c - φ (unit w (s+n)) =
        ∑ k ∈ Finset.range m, z (k+1) := by
    have zero : trunc w x s = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.mp hi),zero_smul]
    rw [trunc,Finset.sum_range_add,show ∑ i ∈ Finset.range s, x i • unit w i = 0 from zero,
      zero_add,map_sum,map_sum,Finset.sum_div]
    simp_rw [col]
    rw [Finset.sum_range_succ',z0,add_sub_cancel_right]
  have conv : Tendsto (fun m => (T^n) (trunc w x m)) atTop (𝓝 ((T^n) (vector h))) := by
    have h' := ((T^(n-t)).continuous.tendsto _).comp lim
    simpa only [Function.comp_def,← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel hn] using h'
  have co : Tendsto (fun m : ℕ => s+(m+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ s+(m+1)) tendsto_id
  have cv := (((φ.continuous.tendsto _).comp (conv.comp co)).div_const c).sub_const
    (φ (unit w (s+n)))
  rw [hφ n hn,zero_div,zero_sub] at cv
  exact cv.congr' (Eventually.of_forall eq)

theorem Action.vanish (ht : Action l p T) (hl : ∀ i, 0 < l i)
    (small : Small (kernel l p s)) (hw : w ≠ 0)
    (h : Bound w x C) (hs : x s ≠ 0) (hz : ∀ i < s, x i = 0)
    (lim : Tendsto (fun m => (T^t) (trunc w x m)) atTop (𝓝 ((T^t) (vector h))))
    (φ : Ambient w →L[ℂ] ℂ) (hφ : ∀ n ≥ t, φ ((T^n) (vector h)) = 0) :
    ∀ n ≥ t, φ (unit w (s+n)) = 0 := by
  obtain ⟨V,hV⟩ := h.coord hw
  have ps := norm_pos_iff.mpr hs
  have hc : 0 ≤ C := by simpa using h id Function.injective_id 0
  refine kills_zero (fun i j => (kernel_pos hl _ _ _ _).le) small (by simp [div_self hs])
    (V := V/‖x s‖) ?_ (C := ‖φ‖ * C / ‖x s‖ + 1) (by positivity) ?_
    (ht.annihilator hl h hs hz lim φ hφ)
  · intro i
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hV _) ps.le
  · intro n _ m
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply le_trans _ (div_le_div_of_nonneg_right (h.dual s n m φ) ps.le)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    simp only [norm_div,div_mul_eq_mul_div,le_refl]


theorem closed_criterion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (cl : IsClosed (S : Set E)) (z : E)
    (h : ∀ φ : E →L[ℂ] ℂ, (∀ y ∈ S, φ y = 0) → φ z = 0) : z ∈ S := by
  by_contra hz
  let : IsClosed (S : Set E) := cl
  have ne : S.mkQL z ≠ 0 := by simpa [Submodule.mkQL_apply] using hz
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ (S.mkQL z) (norm_ne_zero_iff.mpr ne)
  have e : f (S.mkQL z) = 0 := h (f.comp S.mkQL) (fun y hy => by
    have zero : S.mkQL y = 0 := by simpa [Submodule.mkQL_apply] using hy
    rw [ContinuousLinearMap.comp_apply,zero,map_zero])
  rw [hf] at e
  exact (norm_ne_zero_iff.mpr ne) (by simpa using congrArg Complex.re e)

theorem Action.orbit (ht : Action l p T) (hl : ∀ i, 0 < l i)
    (small : Small (kernel l p s)) (hw : w ≠ 0)
    (h : Bound w x C) (hs : x s ≠ 0) (hz : ∀ i < s, x i = 0)
    (lim : Tendsto (fun m => (T^t) (trunc w x m)) atTop (𝓝 ((T^t) (vector h)))) :
    (orbitMap T ((T^t) (vector h))).range.topologicalClosure = tail w (s+t) := by
  let M := (orbitMap T ((T^t) (vector h))).range
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨q,rfl⟩
    change (Polynomial.aeval T q) ((T^t) (vector h)) ∈ tail w (s+t)
    rw [Polynomial.aeval_eq_sum_range,sum_apply]
    apply Submodule.sum_mem
    intro n _
    rw [smul_apply]
    apply Submodule.smul_mem
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (((T^n).continuous.tendsto _).comp lim)
    filter_upwards with m
    change (T^n) ((T^t) (trunc w x m)) ∈ tail w (s+t)
    rw [← mul_apply_eq_comp,← pow_add,trunc,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,ht.power hl]
    by_cases hi : i < s
    · rw [hz i hi,zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (unit_mem w _ _ (by omega)))
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply closed_criterion M.topologicalClosure (Submodule.isClosed_topologicalClosure _) _
    intro φ hφ
    have hpow (n) (hn : t ≤ n) : φ ((T^n) (vector h)) = 0 := by
      apply hφ
      apply Submodule.le_topologicalClosure
      refine ⟨Polynomial.X^(n-t),?_⟩
      change (Polynomial.aeval T (Polynomial.X^(n-t))) ((T^t) (vector h)) = _
      rw [map_pow,Polynomial.aeval_X,← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel hn]
    simpa only [Nat.add_assoc] using
      ht.vanish hl small hw h hs hz lim φ hpow (t+k) (Nat.le_add_right _ _)


/-- Lemma 3.1 in the finite-test realization of the matching completion.
One shift works for every starting coordinate. Before smoothing we require
membership in the completion. After p steps a finite matching bound suffices. -/
theorem cyclic (w : Shift.Space) (hw : w ≠ 0)
    (hp : 0 < p) (ha : Profile a) (hb : 0 < b)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a b) :
    ∃ T : Op (Ambient w), Action l p T ∧
      (∀ {x C} (h : Bound w x C), (T^p) (vector h) ∈ tail w p) ∧
      ∀ {x C} (h : Bound w x C) (s : ℕ), x s ≠ 0 → (∀ i < s, x i = 0) →
        (vector h ∈ tail w 0 → (orbitMap T (vector h)).range.topologicalClosure = tail w s) ∧
        (orbitMap T ((T^p) (vector h))).range.topologicalClosure = tail w (s+p) := by
  have hd := (ha.limit b).congr' e.symm
  obtain ⟨T,ht⟩ := build w hl hd hp
  refine ⟨T,ht,fun h => ht.smooth hl hd hp h,?_⟩
  intro x C h s hs hz
  have sm := profile_small hp ha hb hl e s
  refine ⟨fun hv => ?_,ht.orbit hl sm hw h hs hz (ht.smooth_limit hl hd hp h)⟩
  have lim : Tendsto (fun m => (T^0) (trunc w x m)) atTop (𝓝 ((T^0) (vector h))) := by
    simpa using trunc_limit h 0 hv
  simpa using ht.orbit hl sm hw h hs hz lim

/-- The actual tail weights delivered by the last adjustment in §4. -/
theorem adjusted (w : Shift.Space) (hw : w ≠ 0)
    (hp : 0 < p) (hb : 0 < b) (hl : ∀ i, 0 < l i)
    {m : ℕ → ℂ} (hm : Tendsto (root m) atTop (𝓝 0))
    (e : ∀ᶠ i in atTop, l i = b * weights m i) :
    ∃ T : Op (Ambient w), Action l p T ∧
      ∀ {x C} (h : Bound w x C) (s : ℕ), x s ≠ 0 → (∀ i < s, x i = 0) →
        (orbitMap T ((T^p) (vector h))).range.topologicalClosure = tail w (s+p) := by
  have eq : l =ᶠ[atTop] weight (envelope m) b := by
    filter_upwards [e] with i hi
    rw [hi,weights,weight,mul_assoc]
  obtain ⟨T,ht,_,hc⟩ := cyclic w hw hp (profile_envelope hm) hb hl eq
  exact ⟨T,ht,fun h s hs hz => (hc h s hs hz).2⟩

end MatchSpace
end TQ
end
