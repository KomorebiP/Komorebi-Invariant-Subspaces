module
public import Pencil
public import HalfSpaces
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem chart_deriv {H : ℂ → ℂ} {a y t : ℂ} (ha : 0 < ‖a‖)
    (hd : DifferentiableOn ℂ H (closedBall 0 (1/2)))
    (h : ∀ v : ℂ, ‖v‖ ≤ 1/2 → ‖H v - a*(1+v)‖ ≤ ‖a‖/32)
    (hy : ‖y-a‖ ≤ ‖a‖/8) (ht : ‖t‖ ≤ 1/2) (he : H t = y) :
    ‖t‖ < 1/4 ∧ deriv H t ≠ 0 := by
  let D := fun v : ℂ => H v - a*(1+v)
  have hs : ‖t‖ < 1/4 := by
    have b := norm_sub_le_of_le hy (h t ht)
    rw [← he,show H t - a - (H t - a * (1 + t)) = a * t by ring, norm_mul] at b
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith
  have sub : closedBall t (1/4) ⊆ closedBall (0:ℂ) (1/2) := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv
    rw [mem_closedBall,dist_zero_right]
    linarith [norm_le_norm_sub_add v t]
  have dd : DifferentiableOn ℂ D (closedBall 0 (1/2)) :=
    hd.sub (show DifferentiableOn ℂ (fun t : ℂ => a * (1+t)) _ by fun_prop)
  have est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) (R := 1/4)
    (C := ‖a‖/32) (f := D) (by norm_num)
    (⟨(dd.mono sub).mono ball_subset_closedBall, by
      rw [closure_ball t (by norm_num : (1:ℝ)/4 ≠ 0)]
      exact (dd.mono sub).continuousOn⟩)
    (by intro v hv; exact h v (by simpa using sub (sphere_subset_closedBall hv)))
  have dht := hd.differentiableAt (closedBall_mem_nhds_of_mem (by
    rw [mem_ball,dist_zero_right]; linarith : t ∈ ball (0:ℂ) (1/2)))
  have eq : HasDerivAt D (deriv H t - a) t := by
    simpa [D] using! dht.hasDerivAt.sub (((hasDerivAt_id' t).const_add 1).const_mul a)
  refine ⟨hs,?_⟩
  intro hz
  rw [eq.deriv,hz,zero_sub,norm_neg] at est
  linarith

def scalarD (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s w : ℂ) := 1 - s * φ (resolvent A w x)

theorem scalarD_deriv (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ)
    {w : ℂ} (hw : w ∈ resolventSet ℂ A) :
    HasDerivAt (scalarD A x φ s) (s * φ (resolvent A w (resolvent A w x))) w := by
  have h := (spectrum.hasDerivAt_resolvent_const_left hw).clm_apply (hasDerivAt_const w x)
  have e := (φ.hasFDerivAt.comp_hasDerivAt w h).const_mul s
  simpa [scalarD,Function.comp_def,pow_two] using! e.const_sub 1
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem chart_simple {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (ha : spectralRadius ℂ A = 0) {s : ℂ} (hs : s ≠ 0)
    {z H : ℂ → ℂ} {t : ℂ} (hd : DifferentiableAt ℂ H t)
    (hz : DifferentiableAt ℂ z t) (hn : z t ≠ 0)
    (hH : deriv H t ≠ 0) (he : ∀ᶠ u in 𝓝 t, det A x φ (z u) = Complex.exp (H u)) :
    φ (resolvent A (z t)⁻¹ (resolvent A (z t)⁻¹ x)) ≠ 0 := by
  have hy := (scalarD_deriv A x φ s (Transform.outside A ha (inv_ne_zero hn))).comp
    t (hz.hasDerivAt.inv hn)
  have hl := (hd.hasDerivAt.cexp.const_mul s).const_add (1-s)
  have eq : (scalarD A x φ s ∘ z⁻¹) =ᶠ[𝓝 t] fun u => 1-s+s*Complex.exp (H u) := by
    filter_upwards [he,hz.continuousAt.eventually_ne hn] with u hu hu'
    change 1 - s * φ (resolvent A (z u)⁻¹ x) = _
    rw [← hu,det,← Transform.value A x φ ha (inv_ne_zero hu'),inv_inv]
    ring
  have e := hy.unique (hl.congr_of_eventuallyEq eq)
  intro h
  simp only [h,mul_zero,zero_mul] at e
  exact (mul_ne_zero hs (mul_ne_zero (Complex.exp_ne_zero _) hH)) e.symm

theorem simple_at (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) {s w : ℂ}
    (hs : s ≠ 0) (hw : w ∈ resolventSet ℂ A)
    (hm : w ∈ spectrum ℂ (A + s • φ.smulRight x))
    (ht : φ (resolvent A w (resolvent A w x)) ≠ 0) :
    analyticOrderAt (scalarD A x φ s) w = 1 := by
  have an : AnalyticAt ℂ (scalarD A x φ s) w := by
    have h : DifferentiableOn ℂ (scalarD A x φ s) (resolventSet ℂ A) :=
      fun _ h => (scalarD_deriv A x φ s h).differentiableAt.differentiableWithinAt
    exact h.analyticAt ((spectrum.isOpen_resolventSet A).mem_nhds hw)
  apply an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · exact sub_eq_zero.mpr ((rank_one_spectrum A x φ s w (by simpa [spectrum] using hw)).mp hm).symm
  rw [(scalarD_deriv A x φ s hw).deriv]
  exact mul_ne_zero hs ht
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem simple_in_patch {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (ha : spectralRadius ℂ A = 0) (U : Set ℂ) (z H : ℂ → ℂ) (m q : ℕ)
    (hp : 0 < ‖(m:ℂ) * period‖)
    (hd : DifferentiableOn ℂ H (closedBall (0:ℂ) (1/2)))
    (h : ∀ t : ℂ, ‖t‖ ≤ 1/2 →
      ‖H t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/32)
    (hz : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U ∧ det A x φ (z t) = Complex.exp (H t))
    (dz : DifferentiableOn ℂ z (closedBall 0 (1/2)))
    (hi : Set.InjOn z (closedBall (0:ℂ) (1/2)))
    (s : ℂ) (hs : s ≠ 0) (hne : s ≠ 1)
    (hq : ‖Complex.log ((s-1)/s)‖ + (q:ℝ)*‖period‖ ≤ ‖(m:ℂ)*period‖/8) :
    ∃ f : Fin q → ℂ, Function.Injective f ∧
      ∀ k, f k ∈ U ∩ Eigenvalues (A + s • φ.smulRight x) ∧
        analyticOrderAt (scalarD A x φ s) (f k) = 1 ∧
        φ (resolvent A (f k) (resolvent A (f k) x)) ≠ 0 := by
  let w := (s-1)/s
  have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hs
  let y := fun k : Fin q => Complex.log w + (k.val:ℂ) * period + (m:ℂ)*period
  have size (k : Fin q) : ‖y k - (m:ℂ)*period‖ ≤ ‖(m:ℂ)*period‖/8 := by
    dsimp [y]
    rw [add_sub_cancel_right]
    refine (norm_add_le _ _).trans (le_trans ?_ hq)
    rw [norm_mul, Complex.norm_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (norm_nonneg _))
  choose t ht he using fun k => affine_cover hp hd h (size k)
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
    have hm : (z (t k))⁻¹ ∈ spectrum ℂ (A + s • φ.smulRight x) := by
      rw [spectral_test A x φ ha (inv_ne_zero hn),inv_inv,hw']
      field_simp
      ring
    obtain ⟨hin,hder⟩ := chart_deriv hp hd h (size k) (ht k) (he k)
    have nb : closedBall (0:ℂ) (1/2) ∈ 𝓝 (t k) := by
      apply closedBall_mem_nhds_of_mem
      rw [mem_ball,dist_zero_right]
      linarith
    have hsimp := chart_simple (x := x) (φ := φ) ha hs (hd.differentiableAt nb)
      (dz.differentiableAt nb) hn hder (by
        filter_upwards [nb] with v hv using (hz v (by simpa using hv)).2)
    exact ⟨⟨hu,inv_ne_zero hn,Transform.eigen A x φ ha (inv_ne_zero hn) hm⟩,
      simple_at A x φ hs (Transform.outside A ha (inv_ne_zero hn)) hm hsimp,hsimp⟩
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem resolvent_actions (A : Op E) {w : ℂ} (hw : w ∈ resolventSet ℂ A) (x : E) :
    w • resolvent A w x - A (resolvent A w x) = x ∧
    resolvent A w (w • x - A x) = x := by
  let K := algebraMap ℂ (Op E) w - A
  have u : IsUnit K := hw
  have er : resolvent A w * K = 1 := by rw [spectrum.resolvent_eq hw]; exact u.val_inv_mul
  have el : K * resolvent A w = 1 := by rw [spectrum.resolvent_eq hw]; exact u.mul_val_inv
  constructor
  · change (K * resolvent A w) x = x
    rw [el]; rfl
  · change (resolvent A w * K) x = x
    rw [er]; rfl

def entry (A : Op E) (φ : E →L[ℂ] ℂ) (v : E) (z : ℂ) := φ (resolvent A z v)

theorem entry_an (A : Op E) (φ : E →L[ℂ] ℂ) (v : E) {w : ℂ} (hw : w ∈ resolventSet ℂ A) :
    AnalyticAt ℂ (entry A φ v) w := by
  have h : DifferentiableOn ℂ (entry A φ v) (resolventSet ℂ A) := by
    intro z hz
    have d := (spectrum.hasDerivAt_resolvent_const_left hz).clm_apply (hasDerivAt_const z v)
    exact (φ.hasFDerivAt.comp_hasDerivAt z d).differentiableAt.differentiableWithinAt
  exact h.analyticAt ((spectrum.isOpen_resolventSet A).mem_nhds hw)

theorem entry_step (A : Op E) (φ : E →L[ℂ] ℂ) (v : E) {w : ℂ} (hw : w ∈ resolventSet ℂ A) :
    ∀ᶠ z in 𝓝 w, entry A φ v z = entry A φ v w -
      (z-w) * entry A φ (resolvent A w v) z := by
  filter_upwards [(spectrum.isOpen_resolventSet A).mem_nhds hw] with z hz
  let u := resolvent A w v
  have eq : z • u - A u = v + (z - w) • u := by
    rw [sub_smul, ← (show w • u - A u = v from (resolvent_actions A hw v).1)]
    abel
  have e := congrArg φ (resolvent_actions A hz u).2
  rw [eq,map_add,map_smul,map_add,map_smul,smul_eq_mul] at e
  exact eq_sub_of_add_eq e

theorem drop_order {w c : ℂ} {F G : ℂ → ℂ} {n : ℕ}
    (hc : c ≠ 0) (hg : AnalyticAt ℂ G w)
    (he : ∀ᶠ z in 𝓝 w, F z = (z-w) * (c * G z))
    (ho : analyticOrderAt F w = ↑(n+1 : ℕ)) :
    analyticOrderAt G w = ↑n := by
  let W := fun z : ℂ => z - w
  have aw : AnalyticAt ℂ W w := analyticAt_id.sub analyticAt_const
  have ow : analyticOrderAt W w = 1 :=
    aw.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _)
      (by simp [W,((hasDerivAt_id' w).sub_const w).deriv])
  have ac : AnalyticAt ℂ (fun _ => c) w := analyticAt_const
  have oc : analyticOrderAt (fun _ => c) w = 0 := analyticOrderAt_eq_zero.mpr (.inr hc)
  have e : F =ᶠ[𝓝 w] W * ((fun _ => c) * G) := he
  rw [analyticOrderAt_congr e, analyticOrderAt_mul aw (ac.mul hg),ow,analyticOrderAt_mul ac hg,
    oc,zero_add,Nat.cast_add,Nat.cast_one,add_comm (n:ℕ∞) 1] at ho
  exact (WithTop.add_left_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp ho

theorem entry_zeros (A : Op E) (φ : E →L[ℂ] ℂ) (v : E) {w : ℂ}
    (hw : w ∈ resolventSet ℂ A) (n : ℕ) (ho : analyticOrderAt (entry A φ v) w = ↑n) :
    (∀ i < n, φ (resolvent A w ((resolvent A w ^ i) v)) = 0) ∧
      φ (resolvent A w ((resolvent A w ^ n) v)) ≠ 0 := by
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero] at ho
    exact ⟨by simp,by simpa only [pow_zero,one_apply] using!
      (analyticOrderAt_eq_zero.mp ho).resolve_left (not_not.mpr (entry_an A φ v hw))⟩
  | succ n ih =>
    have z := apply_eq_zero_of_analyticOrderAt_ne_zero (ho ▸
      (show (↑(n+1:ℕ) : ℕ∞) ≠ 0 by simp) : analyticOrderAt (entry A φ v) w ≠ 0)
    have e := drop_order (by simp : (-1:ℂ) ≠ 0) (entry_an A φ (resolvent A w v) hw)
      (F := entry A φ v) (by
        filter_upwards [entry_step A φ v hw] with u hu
        rw [hu,z]
        ring) ho
    obtain ⟨lo,hi⟩ := ih (resolvent A w v) e
    constructor
    · intro i hi'
      cases i with
      | zero => rw [pow_zero]; exact z
      | succ i => rw [pow_succ]; exact lo i (by omega)
    · rw [pow_succ]; exact hi
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A full chain gives independent iterates and the expected nilpotence index. -/
theorem chain_basis (L : Op E) (v : ℕ → E) (n : ℕ)
    (hne : v 0 ≠ 0) (h0 : L (v 0) = 0) (step : ∀ i < n, L (v (i+1)) = v i) :
    LinearIndependent ℂ (fun i : Fin (n+1) => v i.val) ∧
      ∀ i ≤ n, (L^(n+1)) (v i) = 0 := by
  have hit (i : ℕ) (hi : i ≤ n) : (L^i) (v i) = v 0 := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ,mul_apply_eq_comp,step j hi]
      exact ih (by omega)
  have kill (i k : ℕ) (hi : i ≤ n) (hk : i < k) : (L^k) (v i) = 0 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd,add_comm (i+1),pow_add,mul_apply_eq_comp,pow_succ',mul_apply_eq_comp,hit i hi,h0,
      map_zero]
  refine ⟨Fintype.linearIndependent_iff.mpr ?_,fun i hi => kill i _ hi (by omega)⟩
  intro c eq i
  by_contra h
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let m := S.max' hs
  have hm : c m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have e := congrArg (L^m.val) eq
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem m (Finset.mem_univ m)] at e
  · rw [map_smul,hit _ (Nat.le_of_lt_succ m.isLt)] at e
    exact (smul_ne_zero hm hne) e
  · intro j _ hj
    by_cases h' : c j = 0
    · rw [h',zero_smul,map_zero]
    have hjm : j ≤ m := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    rw [map_smul,kill _ _ (Nat.le_of_lt_succ j.isLt) (Fin.lt_def.mp (lt_of_le_of_ne hjm hj)),smul_zero]

/-- A row kills the range and separates the last vector from its predecessors.
The reduced right inverse then preserves the span. -/
theorem chain_complete (L R : Op E) (v : ℕ → E) (τ : E →L[ℂ] ℂ) (n : ℕ)
    (inc : ∀ i, R (v i) = v (i+1))
    (hz : ∀ i < n, τ (v i) = 0) (ht : τ (v n) ≠ 0)
    (ann : ∀ y, τ (L y) = 0) (corr : ∀ y, ∃ c : ℂ, R (L y) = y - c • v 0) :
    ∀ k : ℕ, ∀ y : E, (L^k) y = 0 →
      y ∈ Submodule.span ℂ (Set.range (fun i : Fin (n+1) => v i.val)) := by
  let M := Submodule.span ℂ (Set.range (fun i : Fin (n+1) => v i.val))
  have mem (i : ℕ) (hi : i ≤ n) : v i ∈ M :=
    Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩
  let P : Op E := 1 - (τ (v n))⁻¹ • τ.smulRight (v n)
  have preserve (y : E) (hy : y ∈ M) : R (P y) ∈ M := by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ih ik => rw [map_add,map_add]; exact M.add_mem ih ik
    | smul c a _ ih => rw [map_smul,map_smul]; exact M.smul_mem c ih
    | mem z h =>
      obtain ⟨i,rfl⟩ := h
      change R (v i.val - (τ (v n))⁻¹ • (τ (v i.val) • v n)) ∈ M
      by_cases hlt : i.val < n
      · rw [hz _ hlt,zero_smul,smul_zero,sub_zero,inc]
        exact mem _ hlt
      · have eq : i.val = n := by omega
        rw [eq,smul_smul,inv_mul_cancel₀ ht,one_smul,sub_self,map_zero]
        exact M.zero_mem
  intro k
  induction k with
  | zero =>
    intro y hy
    change y = 0 at hy
    rw [hy]
    exact M.zero_mem
  | succ k ih =>
    intro y hy
    rw [pow_succ,mul_apply_eq_comp] at hy
    have e := preserve _ (ih _ hy)
    have ep : P (L y) = L y := by
      change L y - (τ (v n))⁻¹ • (τ (L y) • v n) = _
      rw [ann,zero_smul,smul_zero,sub_zero]
    obtain ⟨c,hc⟩ := corr y
    rw [ep,hc] at e
    simpa using M.add_mem e (M.smul_mem c (mem 0 (Nat.zero_le n)))
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The algebraic multiplicity of an isolated spectral point, with stabilization
of the generalized eigenspace at the exact claimed power. -/
def Multiplicity (B : Op E) (w : ℂ) (m : ℕ) : Prop :=
  let L : Op E := algebraMap ℂ (Op E) w - B
  let K := LinearMap.ker ((L^m).toLinearMap)
  Module.Finite ℂ K ∧ Module.finrank ℂ K = m ∧
    ∀ k : ℕ, ∀ y : E, (L^k) y = 0 → y ∈ K

theorem order_multiplicity (A : Op E) (x : E) (φ : E →L[ℂ] ℂ) (s : ℂ) (hs : s ≠ 0)
    {w : ℂ} (hw : w ∈ resolventSet ℂ A) (n : ℕ)
    (ho : analyticOrderAt (scalarD A x φ s) w = ↑(n+1:ℕ)) :
    Multiplicity (A + s • φ.smulRight x) w (n+1) := by
  let R := resolvent A w
  let v := fun j : ℕ => (R^j) (R x)
  let τ := φ.comp R
  let L : Op E := algebraMap ℂ (Op E) w - (A + s • φ.smulRight x)
  have root : s * φ (R x) = 1 := by
    have e := apply_eq_zero_of_analyticOrderAt_ne_zero (show analyticOrderAt
        (scalarD A x φ s) w ≠ 0 by rw [ho];simp)
    exact (sub_eq_zero.mp e).symm
  have fd : analyticOrderAt (entry A φ (R x)) w = ↑n := by
    apply drop_order hs (entry_an A φ (R x) hw) _ ho
    filter_upwards [entry_step A φ x hw] with z hz
    change 1 - s * entry A φ x z = _
    change s * entry A φ x w = 1 at root
    change 1 - s * entry A φ x z = (z-w) * (s * entry A φ (resolvent A w x) z)
    rw [hz]
    linear_combination -root
  obtain ⟨hz,ht⟩ := entry_zeros A φ (R x) hw n fd
  have inc (j : ℕ) : R (v j) = v (j+1) := by unfold v; rw [pow_succ']; rfl
  have act (y : E) : L y = (w • y - A y) - (s*φ y) • x := by
    change w • y - (A y + s • (φ y • x)) = _
    rw [smul_smul,sub_add_eq_sub_sub]
  have eq (y : E) : R (L y) = y - (s * φ y) • R x := by
    rw [act,map_sub,map_smul,(resolvent_actions A hw y).2]
  have ann (y : E) : τ (L y) = 0 := by
    change φ (R (L y)) = 0
    rw [eq,map_sub,map_smul,smul_eq_mul,mul_comm s (φ y),mul_assoc,root,mul_one,sub_self]
  have ne : v 0 ≠ 0 := by
    change R x ≠ 0
    intro h
    simp [h] at root
  have zero : L (v 0) = 0 := by
    change L (R x) = _
    rw [act,root,one_smul,(resolvent_actions A hw x).1,sub_self]
  have step (i : ℕ) (hi : i < n) : L (v (i+1)) = v i := by
    have hi' : φ (R (v i)) = 0 := hz i hi
    rw [← inc,act,hi',mul_zero,zero_smul,sub_zero]
    exact (resolvent_actions A hw (v i)).1
  obtain ⟨li,kill⟩ := chain_basis L v n ne zero step
  have all := chain_complete L R v τ n inc hz ht ann (fun y => ⟨_,eq y⟩)
  let M := Submodule.span ℂ (Set.range (fun i : Fin (n+1) => v i.val))
  have ek : LinearMap.ker ((L^(n+1)).toLinearMap) = M := by
    apply le_antisymm (fun y hy => all _ y hy)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact kill _ (Nat.le_of_lt_succ i.isLt)
  change Module.Finite ℂ ↥(LinearMap.ker ((L^(n+1)).toLinearMap)) ∧
    Module.finrank ℂ ↥(LinearMap.ker ((L^(n+1)).toLinearMap)) = n+1 ∧
    ∀ k : ℕ, ∀ y : E, (L^k) y = 0 → y ∈ LinearMap.ker ((L^(n+1)).toLinearMap)
  rw [ek]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _), by simpa using finrank_span_eq_card li,all⟩
end TQ
end
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem prescribed_order {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (ha : spectralRadius ℂ A = 0)
    (hΩ : Differentiable ℂ Ω) {w : ℂ} (hw : w ≠ 0) :
    analyticOrderAt (scalarD A x φ 1) w = analyticOrderAt Ω w⁻¹ := by
  obtain ⟨g,hg,_,_,he⟩ := limiting_det d ha
  have h : (scalarD A x φ 1) =ᶠ[𝓝 w] (Ω * (Complex.exp ∘ g)) ∘ Inv.inv := by
    filter_upwards [eventually_ne_nhds hw] with u hu
    change 1 - 1 * φ (resolvent A u x) = Ω u⁻¹ * Complex.exp (g u⁻¹)
    rw [← he,det,Transform.value A x φ ha hu,one_mul]
  rw [analyticOrderAt_congr h,analyticOrderAt_comp_of_deriv_ne_zero
    (analyticAt_inv hw) (by rw [deriv_inv]; simp [hw])]
  rw [analyticOrderAt_mul (hΩ.analyticAt _) (hg.analyticAt _).cexp]
  have ez : analyticOrderAt (Complex.exp ∘ g) w⁻¹ = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (Complex.exp_ne_zero _))
  rw [ez,add_zero]

theorem prescribed_multiplicity {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {Ω : ℂ → ℂ}
    (d : Data A x φ Ω) (ha : spectralRadius ℂ A = 0)
    (hΩ : Differentiable ℂ Ω) {w : ℂ} (hw : w ≠ 0) (n : ℕ)
    (ho : analyticOrderAt Ω w⁻¹ = ↑(n+1:ℕ)) :
    Multiplicity (A + φ.smulRight x) w (n+1) := by
  simpa using order_multiplicity A x φ 1 one_ne_zero (Transform.outside A ha hw) n
    ((prescribed_order d ha hΩ hw).trans ho)

theorem multiplicity_patch {A : Op E} {x : E} {φ : E →L[ℂ] ℂ}
    (ha : spectralRadius ℂ A = 0) (U : Set ℂ) (z H : ℂ → ℂ) (m q : ℕ)
    (hp : 0 < ‖(m:ℂ) * period‖)
    (hd : DifferentiableOn ℂ H (closedBall (0:ℂ) (1/2)))
    (h : ∀ t : ℂ, ‖t‖ ≤ 1/2 →
      ‖H t - (m:ℂ)*period*(1+t)‖ ≤ ‖(m:ℂ)*period‖/32)
    (hz : ∀ t : ℂ, ‖t‖ ≤ 1/2 → (z t)⁻¹ ∈ U ∧ det A x φ (z t) = Complex.exp (H t))
    (dz : DifferentiableOn ℂ z (closedBall 0 (1/2)))
    (hi : Set.InjOn z (closedBall (0:ℂ) (1/2)))
    (s : ℂ) (hs : s ≠ 0) (hne : s ≠ 1)
    (hq : ‖Complex.log ((s-1)/s)‖ + (q:ℝ)*‖period‖ ≤ ‖(m:ℂ)*period‖/8) :
    ∃ f : Fin q → ℂ, Function.Injective f ∧
      ∀ k, f k ∈ U ∩ Eigenvalues (A + s • φ.smulRight x) ∧
        Multiplicity (A + s • φ.smulRight x) (f k) 1 := by
  obtain ⟨f,hf,hf'⟩ := simple_in_patch ha U z H m q hp hd h hz dz hi s hs hne hq
  refine ⟨f,hf,fun k => ⟨(hf' k).1,?_⟩⟩
  apply order_multiplicity A x φ s hs (Transform.outside A ha (hf' k).1.2.1) 0
  simpa using (hf' k).2.1
end TQ
end
