module
public import Schedule
public import Mathlib.Analysis.Complex.TaylorSeries
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Jet
open Polynomial
/-- Polynomials storing a prescribed initial list of Taylor coefficients. -/
def trunc (n : ℕ) (a : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range n, Polynomial.C (a i) * X^i

theorem coeff_trunc (n k : ℕ) (a : ℕ → ℂ) :
    (trunc n a).coeff k = if k < n then a k else 0 := by
  simp [trunc,coeff_C_mul,coeff_X_pow]

theorem deriv_poly (p : ℂ[X]) (i : ℕ) :
    iteratedDeriv i (fun z => p.eval z) 0 = p.coeff i * i.factorial := by
  let n := p.natDegree+i+1
  have lt : p.natDegree < n := by omega
  have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simp_rw [Polynomial.eval_eq_sum_range' lt]
  simp (disch := fun_prop) only [iteratedDeriv_fun_sum, iteratedDeriv_const_mul,
    iteratedDeriv_fun_pow_zero]
  simp [hi]

def coeffAt (f : ℂ → ℂ) (i : ℕ) := iteratedDeriv i f 0 / (i.factorial:ℂ)

theorem poly_coeff (p : ℂ[X]) (i : ℕ) :
    coeffAt (fun z => p.eval z) i = p.coeff i := by
  rw [coeffAt,deriv_poly,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero i)]

theorem vanish {f g : ℂ → ℂ} {n : ℕ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    (∀ i < n, coeffAt f i = coeffAt g i) ↔
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z - g z = z^n * a z := by
  have h := hf.fun_sub hg
  have e := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := n) h).symm.trans
    (natCast_le_analyticOrderAt h)
  have cancel (i : ℕ) (a b : ℂ) :
      a / (i.factorial:ℂ) = b / (i.factorial:ℂ) ↔ a = b :=
    div_left_inj' (by exact_mod_cast Nat.factorial_ne_zero i)
  simpa only [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_eq_zero,sub_zero,
    smul_eq_mul,coeffAt,cancel] using e

/-- Factoring out the first power at zero makes the exponential
preserve divisibility of germs. -/
theorem exp_factor : ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), Complex.exp z - 1 = z * a z := by
  have h : AnalyticAt ℂ (fun z : ℂ => Complex.exp z - 1) 0 :=
    (Complex.differentiable_exp.analyticAt _).fun_sub analyticAt_const
  have lo : ↑(1:ℕ) ≤ analyticOrderAt (fun z : ℂ => Complex.exp z - 1) 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).mpr
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  simpa only [sub_zero,pow_one,smul_eq_mul] using (natCast_le_analyticOrderAt h).mp lo

def target (c : ℕ → ℂ) (K : ℕ) : ℕ → ℂ
  | 0 => 0
  | k+1 => if k = K+1 then 1 else c k

def desired (c : ℕ → ℂ) (K : ℕ) (z : ℂ) :=
  (trunc (K+3) (target c K)).eval z

theorem desired_zero (c : ℕ → ℂ) (K : ℕ) : desired c K 0 = 0 := by
  rw [desired,← coeff_zero_eq_eval_zero,coeff_trunc,ite_eq_left (by omega)]
  rfl

def germ (Ω : ℂ → ℂ) (c : ℕ → ℂ) (K : ℕ) (z : ℂ) :=
  Complex.log ((1 - desired c K z) / Ω z)

def seed (Ω : ℂ → ℂ) (c : ℕ → ℂ) (K : ℕ) :=
  trunc (K+3) (coeffAt (germ Ω c K)) + X^(K+3)

variable {Ω : ℂ → ℂ} {c : ℕ → ℂ} {K : ℕ}

theorem germ_zero (h0 : Ω 0 = 1) : germ Ω c K 0 = 0 := by
  simp [germ,desired_zero,h0]

theorem seed_zero (h0 : Ω 0 = 1) : (seed Ω c K).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,seed,coeff_add,coeff_trunc,coeff_X_pow,
    ite_eq_left (by omega),ite_eq_right (by omega),add_zero]
  simp [coeffAt,germ_zero h0]

theorem seed_mark : (seed Ω c K).coeff (K+3) = 1 := by
  simp [seed,coeff_add,coeff_trunc,coeff_X_pow]

theorem germ_data (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) :
    AnalyticAt ℂ (germ Ω c K) 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      Ω z * Complex.exp (germ Ω c K z) = 1 - desired c K z := by
  let f := fun z => (1 - desired c K z) / Ω z
  have hD : Differentiable ℂ (desired c K) := Polynomial.differentiable _
  have ha : AnalyticAt ℂ f 0 := (analyticAt_const.fun_sub (hD.analyticAt 0)).div
    (hΩ.analyticAt 0) (by rw [h0]; norm_num)
  have hf : f 0 = 1 := by simp [f,desired_zero,h0]
  have sl : ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ Complex.slitPlane :=
    ha.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by rw [hf]; exact Complex.one_mem_slitPlane))
  constructor
  · apply DifferentiableOn.analyticAt (s := {z | AnalyticAt ℂ f z ∧ f z ∈ Complex.slitPlane})
    · exact fun _ hz => (hz.1.differentiableAt.clog hz.2).differentiableWithinAt
    · exact ha.eventually_analyticAt.and sl
  · filter_upwards [sl,(hΩ 0).continuousAt.eventually_ne (by rw [h0]; norm_num : Ω 0 ≠ 0)]
      with z hs hz
    change Ω z * Complex.exp (Complex.log (f z)) = _
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hs)]
    exact mul_div_cancel₀ _ hz

def defect (Ω u : ℂ → ℂ) (z : ℂ) := 1 - Ω z * Complex.exp (u z)

theorem of_germ (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (match0 : ∀ i < K+3, coeffAt u i = coeffAt (germ Ω c K) i) :
    ∀ i < K+3, coeffAt (defect Ω u) i = target c K i := by
  let f := germ Ω c K
  have ⟨hf,he⟩ : AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      Ω z * Complex.exp (f z) = 1 - desired c K z := germ_data hΩ h0
  obtain ⟨a,ha,hfac⟩ := (vanish hu hf).mp match0
  have hdiff : AnalyticAt ℂ (fun z => u z - f z) 0 := hu.fun_sub hf
  have hz : u 0 - f 0 = 0 := by simpa using hfac.self_of_nhds
  have lim : Tendsto (fun z => u z - f z) (𝓝 0) (𝓝 0) :=
    by simpa only [hz] using hdiff.continuousAt.tendsto
  obtain ⟨b,hb,hexp⟩ := exp_factor
  have hD : AnalyticAt ℂ (desired c K) 0 := (Polynomial.differentiable _).analyticAt 0
  have hd : AnalyticAt ℂ (defect Ω u) 0 :=
    analyticAt_const.fun_sub ((hΩ.analyticAt 0).mul hu.cexp)
  have matchD : ∀ i < K+3, coeffAt (defect Ω u) i = coeffAt (desired c K) i := by
    apply (vanish hd hD).mpr
    refine ⟨fun z => -(Ω z * Complex.exp (f z) * (a z * b (u z - f z))),
      (((hΩ.analyticAt _).mul hf.cexp).mul (ha.mul (hb.comp_of_eq hdiff hz))).neg,?_⟩
    filter_upwards [hfac,he,lim.eventually hexp] with z hA hE hB
    have eq : Complex.exp (u z) = Complex.exp (f z) * (1 + z^(K+3) * a z * b (u z - f z)) := by
      rw [← hA,← hB,add_sub_cancel,← Complex.exp_add]
      congr 1
      ring
    rw [defect,eq]
    linear_combination -hE
  intro i hi
  rw [matchD i hi]
  exact (poly_coeff (trunc (K+3) (target c K)) i).trans (by rw [coeff_trunc,ite_eq_left hi])

theorem coeff_preserved (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) {p : ℂ[X]}
    (jet : ∀ k ≤ K+3, p.coeff k = (seed Ω c K).coeff k) :
    ∀ i < K+3, coeffAt (defect Ω (fun z => p.eval z)) i = target c K i := by
  apply of_germ hΩ h0 (p.differentiable.analyticAt 0)
  intro k hk
  rw [poly_coeff,jet k hk.le,seed,coeff_add,coeff_trunc,ite_eq_left hk,coeff_X_pow,
    ite_eq_right hk.ne,add_zero]

theorem expansion {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 0) (z : ℂ) :
    HasSum (fun k => z^(k+1)*coeffAt f (k+1)) (f z) := by
  let a := fun n => z^n * coeffAt f n
  have h : HasSum a (f z) := by
    refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun ?_
    intro i
    dsimp only [a,coeffAt]
    rw [smul_eq_mul,smul_eq_mul,sub_zero]
    ring
  apply (hasSum_nat_add_iff (f := a) 1).mpr
  simpa [a,coeffAt,h0] using h

theorem zero_head (a : ℕ → ℂ)
    (h : ∀ z : ℂ, z ≠ 0 → HasSum (fun k => z^k * a k) 0) : a 0 = 0 := by
  have ha : Summable a := by simpa using (h 1 one_ne_zero).summable
  obtain ⟨C,hC⟩ := ha.tendsto_atTop_zero.norm.bddAbove_range
  have lim : Tendsto (fun z : ℂ => ∑' k : ℕ, z^k * a k) (𝓝[≠] 0)
      (𝓝 (∑' k : ℕ, (0:ℂ)^k * a k)) := by
    have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_tsum_of_dominated_convergence (f := fun z k => z^k*a k)
      (g := fun k => (0:ℂ)^k*a k) (summable_geometric_two.mul_right C)
      (fun k => (hz.pow k).mul_const _) ?_
    filter_upwards [hz.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < (1/2:ℝ))] with z hz'
    intro k
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz'.le _)
      (hC (Set.mem_range_self k)) (norm_nonneg _) (by positivity)
  have hz : (fun z : ℂ => ∑' k : ℕ, z^k*a k) =ᶠ[𝓝[≠] 0] fun _ => 0 :=
    eventually_mem_nhdsWithin.mono fun z hz => (h z hz).tsum_eq
  have eq := tendsto_nhds_unique lim hz.tendsto
  rwa [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk,zero_mul]),pow_zero,one_mul] at eq

theorem zero_series (a : ℕ → ℂ)
    (h : ∀ z : ℂ, z ≠ 0 → HasSum (fun k => z^k * a k) 0) (n : ℕ) : a n = 0 := by
  induction n generalizing a with
  | zero => exact zero_head a h
  | succ n ih =>
    apply ih (fun k => a (k+1))
    intro z hz
    have ht : HasSum (fun k : ℕ => z^(k+1) * a (k+1)) 0 := by
      apply (hasSum_nat_add_iff (f := fun k => z^k * a k) 1).mpr
      simpa [zero_head a h] using (h z hz)
    have hv := ht.mul_left z⁻¹
    rw [mul_zero] at hv
    refine hv.congr_fun (fun k => ?_)
    rw [pow_succ',← mul_assoc,← mul_assoc,inv_mul_cancel₀ hz,one_mul]

theorem series_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 0)
    (m : ℕ → ℂ) (series : ∀ z : ℂ, HasSum (fun k => z^(k+1)*m k) (f z))
    (n : ℕ) : m n = coeffAt f (n+1) := by
  apply sub_eq_zero.mp
  refine zero_series (fun k => m k - coeffAt f (k+1)) ?_ n
  intro z hz
  have h := ((series z).sub (expansion hf h0 z)).mul_left z⁻¹
  rw [sub_self,mul_zero] at h
  refine h.congr_fun (fun k => ?_)
  rw [← mul_sub,pow_succ',← mul_assoc,← mul_assoc,inv_mul_cancel₀ hz,one_mul]

/-- The series coefficients of every admissible stage are forced by
the original data. No assumption about stabilization is required. -/
theorem moments (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) {p : ℂ[X]}
    (jet : ∀ k ≤ K+3, p.coeff k = (seed Ω c K).coeff k)
    (m : ℕ → ℂ) (series : ∀ z : ℂ, HasSum (fun k => z^(k+1)*m k)
      (1-Ω z * Complex.exp (p.eval z))) :
    (∀ i ≤ K, m i = c i) ∧ m (K+1) = 1 := by
  let f := defect Ω (fun z => p.eval z)
  have hf : Differentiable ℂ f :=
    differentiable_const 1 |>.sub (hΩ.mul p.differentiable.cexp)
  have hzero : f 0 = 0 := by
    have eq : p.eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero,jet 0 (Nat.zero_le _),coeff_zero_eq_eval_zero,seed_zero h0]
    simp [f,defect,eq,h0]
  have ht (i : ℕ) (hi : i ≤ K+1) :
      m i = target c K (i+1) := (series_coeff hf hzero m series i).trans
    (coeff_preserved hΩ h0 jet _ (by omega))
  constructor
  · intro i hi
    rw [ht i (by omega),target,ite_eq_right (by omega)]
  · rw [ht _ le_rfl,target,ite_eq_left rfl]

end Jet
open Schedule

variable {σ : Type*} {e : Extension σ} {Ω : ℂ → ℂ} {c : ℕ → ℂ} {K : ℕ}
  {req : Requests}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E}
  {r : Run e Ω req (K+3)}

theorem forced_moments (d : Cuts r E F x)
    (hs : e.p (r.a 0).state = Jet.seed Ω c K)
    (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) (n : ℕ) :
    (∀ i ≤ K, d.m n i = c i) ∧ d.m n (K+1) = 1 :=
  Jet.moments hΩ h0 (fun j hj => (r.jet n j hj).trans
    (congrArg (fun q : ℂ[X] => q.coeff j) hs)) (d.m n) (d.series n)

/-- The seed, schedule and model estimates imply the whole spectral
conclusion at a realization with continuous-dual separation. -/
theorem from_cuts [CompleteSpace E] [Nontrivial E] [Nontrivial F]
    (d : Cuts r E F x) (hs : e.p (r.a 0).state = Jet.seed Ω c K)
    (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (sep : ∀ (y : E) (ψ : E →L[ℂ] ℂ), y ≠ 0 → ψ ≠ 0 → Nonempty (CutTest d.B y ψ)) :
    ∃ (T : Op E) (φ : E →L[ℂ] ℂ),
      Tendsto d.B atTop (𝓝 T) ∧ Tendsto d.f atTop (𝓝 φ) ∧
      x ≠ 0 ∧ φ ≠ 0 ∧ (∀ k ≤ K, φ ((T^k) x) = c k) ∧
      NoInvariant T ∧ (∀ y : E, y ≠ 0 → ∀ k : ℕ, DenseRange (orbitMap T ((T^k) y))) ∧
      spectrum ℂ T = {0} ∧
      spectrum ℂ (T + φ.smulRight x) = insert 0 {w : ℂ | w ≠ 0 ∧ Ω w⁻¹ = 0} ∧
      (∀ (w : ℂ), w ≠ 0 → ∀ n : ℕ, analyticOrderAt Ω w⁻¹ = ↑(n+1:ℕ) →
        Multiplicity (T + φ.smulRight x) w (n+1)) ∧
      ∀ l, Supply T x φ (req.U l) (req.q l) := by
  exact d.scheduled (by rw [hs,Jet.seed_zero h0]) hΩ sep K c
    (fun i hi => Eventually.of_forall fun n => (forced_moments d hs hΩ h0 n).1 i hi)
    (Eventually.of_forall fun n => (forced_moments d hs hΩ h0 n).2)

end TQ
end
