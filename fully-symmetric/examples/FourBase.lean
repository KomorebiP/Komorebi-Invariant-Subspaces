import Endpoint
open KomorebiLp MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder
noncomputable section
open Beyond Set ContinuousLinearMap TopologicalSpace
open Beyond.Rearrange
namespace Paper
set_option maxHeartbeats 1600000

namespace Four
open Beyond.Band
/- The actual Lebesgue calculation uses half-open cells. Changing the endpoints
of finitely many intervals has no effect on any of these integrals. -/
abbrev J₁ := Ioc (0:ℝ) (1/4)
abbrev J₂ := Ioc (1/4:ℝ) (1/2)
abbrev J₃ := Ioc (1/2:ℝ) (3/4)
abbrev J₄ := Ioc (3/4:ℝ) 1
abbrev D := Ioc (0:ℝ) (1/2)
abbrev E := Ioc (1/2:ℝ) 1

theorem meas {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hl : a < b) :
    μ.real (Ioc a b) = b-a := by
  rw [μ,measureReal_restrict_apply measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc a b ⊆ Icc 0 1 from fun _ h => ⟨ha.trans h.1.le,h.2.trans hb⟩),
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hl.le)]

theorem split {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} (hu : Integrable u μ) {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    (∫ t in Ioc a c, u t ∂μ) = (∫ t in Ioc a b, u t ∂μ) + ∫ t in Ioc b c, u t ∂μ := by
  rw [← setIntegral_union (show Disjoint (Ioc a b) (Ioc b c) from disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr h₁.2 h₂.1) measurableSet_Ioc
    (hu.integrableOn (s := Ioc a b)) (hu.integrableOn (s := Ioc b c)),Ioc_union_Ioc_eq_Ioc h k]

theorem both {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} (hu : Integrable u μ) :
    (∫ t, u t ∂μ) = (∫ t in D, u t ∂μ) + ∫ t in E, u t ∂μ := by
  have h : μ.restrict (Ioc 0 1) = μ := by
    rw [μ,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Icc_self]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  exact (show (∫ t, u t ∂μ) = ∫ t in Ioc 0 1, u t ∂μ from by rw [h]).trans
    (split hu (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem quarters {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → V} (hu : Integrable u μ) :
    (∫ t, u t ∂μ) = ((∫ t in J₁, u t ∂μ) + ∫ t in J₂, u t ∂μ) +
      ((∫ t in J₃, u t ∂μ) + ∫ t in J₄, u t ∂μ) := by
  rw [both hu,split hu (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1/2),
    split hu (by norm_num : (1/2:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) ≤ 1)]

theorem sizes : μ.real J₁ = 1/4 ∧ μ.real J₂ = 1/4 ∧ μ.real J₃ = 1/4 ∧
    μ.real J₄ = 1/4 ∧ μ.real D = 1/2 ∧ μ.real E = 1/2 := by
  unfold J₁ J₂ J₃ J₄ D E
  repeat' first | constructor | rw [meas (by norm_num) (by norm_num) (by norm_num)]; norm_num

def row (s : Set ℝ) (hs : MeasurableSet s) : Lo →L[ℂ] ℂ := B (mark ∞ s hs)
theorem row_val (s : Set ℝ) (hs : MeasurableSet s) (v : Lo) :
    row s hs v = ∫ t in s, v t ∂μ := by
  rw [row,B,WeakEndpoint.integralPairing_apply,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (c := (1:ℂ))
    (hs := hs) (hμs := measure_ne_top μ s)] with t h
  unfold mark
  by_cases ht : t ∈ s <;> simp [h,ht]

abbrev q₁ := row J₁ measurableSet_Ioc
abbrev q₂ := row J₂ measurableSet_Ioc
abbrev q₃ := row J₃ measurableSet_Ioc
abbrev q₄ := row J₄ measurableSet_Ioc
def lo : Lo →L[ℂ] ℂ := q₂ + q₃ + (2:ℂ) • q₄
def hi : Lo →L[ℂ] ℂ := (2:ℂ) • q₁ + q₂ + q₃
def op : Lo →L[ℂ] Hi := lo.smulRight (mark ∞ D measurableSet_Ioc) +
  hi.smulRight (mark ∞ E measurableSet_Ioc)
def A : Op Lo := incl.comp op

theorem on_halves (v : Lo) : op v =ᵐ[μ] fun t =>
    if t ≤ 1/2 then lo v else hi v := by
  unfold op
  rw [add_apply,smulRight_apply,smulRight_apply]
  filter_upwards [Example.ae_window,Lp.coeFn_add
    (lo v • mark ∞ D measurableSet_Ioc) (hi v • mark ∞ E measurableSet_Ioc),
    Lp.coeFn_smul (lo v) (mark ∞ D measurableSet_Ioc),
    Lp.coeFn_smul (hi v) (mark ∞ E measurableSet_Ioc),
    indicatorConstLp_coeFn (p := ∞) (hs := show MeasurableSet D from measurableSet_Ioc)
      (hμs := measure_ne_top μ D) (c := (1:ℂ)),
    indicatorConstLp_coeFn (p := ∞) (hs := show MeasurableSet E from measurableSet_Ioc)
      (hμs := measure_ne_top μ E) (c := (1:ℂ))] with t ht he hl hr hd hf
  rw [he,Pi.add_apply,hl,hr,Pi.smul_apply,Pi.smul_apply,mark,mark,hd,hf]
  by_cases h : t ≤ 1/2
  · rw [ite_eq_left h]
    simp [indicator_of_mem (show t ∈ D from ⟨ht.1,h⟩),indicator_of_notMem
      (show t ∉ E from fun he => not_lt.mpr h he.1)]
  · rw [ite_eq_right h]
    simp [indicator_of_mem (show t ∈ E from ⟨lt_of_not_ge h,ht.2.le⟩),
      indicator_of_notMem (show t ∉ D from fun he => h he.2)]

theorem measure_output (v : Lo) : ‖A v‖ = ‖lo v‖/2 + ‖hi v‖/2 := by
  have hv := ((Lp.memLp (A v)).integrable le_rfl).norm
  have hr : A v =ᵐ[μ] fun t => if t ≤ 1/2 then lo v else hi v :=
    (down_eq _).trans (on_halves v)
  have d : (fun t => ‖A v t‖) =ᵐ[μ.restrict D] fun _ => ‖lo v‖ := by
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (show MeasurableSet D from measurableSet_Ioc)] with t h ht
    rw [h,ite_eq_left ht.2]
  have e : (fun t => ‖A v t‖) =ᵐ[μ.restrict E] fun _ => ‖hi v‖ := by
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_mem (show MeasurableSet E from measurableSet_Ioc)] with t h ht
    rw [h,ite_eq_right (not_le.mpr ht.1)]
  rw [L1.norm_eq_integral_norm,both hv,integral_congr_ae d,integral_congr_ae e,
    setIntegral_const,setIntegral_const,sizes.2.2.2.2.1,sizes.2.2.2.2.2,smul_eq_mul,smul_eq_mul]
  ring

theorem row_norm (s : Set ℝ) (hs : MeasurableSet s) (v : Lo) :
    ‖row s hs v‖ ≤ ∫ t in s, ‖v t‖ ∂μ := by
  rw [row_val]
  exact norm_integral_le_integral_norm _

theorem values (v : Lo) :
    lo v = q₂ v + q₃ v + 2 * q₄ v ∧ hi v = 2 * q₁ v + q₂ v + q₃ v := by
  simp [lo,hi,smul_eq_mul]

theorem row_bounds (v : Lo) :
    ‖lo v‖ ≤ ‖q₂ v‖ + ‖q₃ v‖ + 2*‖q₄ v‖ ∧
    ‖hi v‖ ≤ 2*‖q₁ v‖ + ‖q₂ v‖ + ‖q₃ v‖ := by
  rw [(values v).1,(values v).2]
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]
    exact add_le_add (norm_add_le _ _) le_rfl
  · apply (norm_add_le _ _).trans
    refine add_le_add ?_ le_rfl
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]

theorem contraction : ball A := by
  refine ⟨opNorm_le_bound _ zero_le_one ?_,op.comp incl,?_,opNorm_le_bound _ zero_le_one ?_⟩
  · intro v
    have hv := ((Lp.memLp v).integrable le_rfl).norm
    obtain ⟨hl,hr⟩ := row_bounds v
    rw [one_mul,measure_output,L1.norm_eq_integral_norm,quarters hv]
    unfold q₂ q₃ q₄ at hl
    unfold q₁ q₂ q₃ at hr
    linarith [row_norm J₁ measurableSet_Ioc v,row_norm J₂ measurableSet_Ioc v,
      row_norm J₃ measurableSet_Ioc v,row_norm J₄ measurableSet_Ioc v]
  · intro v w h
    rw [show v = incl w from Lp.ext (h.trans (down_eq w).symm)]
    exact down_eq _
  · intro w
    have b (s : Set ℝ) (hs : MeasurableSet s) (hm : μ.real s = 1/4) :
        ‖row s hs (incl w)‖ ≤ ‖w‖/4 := by
      apply (row_norm s hs _).trans
      have h : (∫ t in s, ‖incl w t‖ ∂μ) ≤ ∫ _ in s, ‖w‖ ∂μ := by
        apply integral_mono_ae (((Lp.memLp _).integrable le_rfl).norm.integrableOn)
          (integrable_const _)
        filter_upwards [ae_restrict_of_ae (down_eq w),ae_restrict_of_ae (high w)] with t ht he
        exact (congrArg norm ht).le.trans he
      rw [setIntegral_const,hm,smul_eq_mul] at h
      linarith
    have h₁ : ‖q₁ (incl w)‖ ≤ ‖w‖/4 := b _ _ sizes.1
    have h₂ : ‖q₂ (incl w)‖ ≤ ‖w‖/4 := b _ _ sizes.2.1
    have h₃ : ‖q₃ (incl w)‖ ≤ ‖w‖/4 := b _ _ sizes.2.2.1
    have h₄ : ‖q₄ (incl w)‖ ≤ ‖w‖/4 := b _ _ sizes.2.2.2.1
    obtain ⟨hl,hr⟩ := row_bounds (incl w)
    have e : ∀ᵐ t ∂μ, ‖op (incl w) t‖ ≤ ‖w‖ := by
      filter_upwards [on_halves (incl w)] with t ht
      rw [ht]
      split_ifs <;> linarith
    simpa using Lp.norm_le_of_ae_bound (norm_nonneg w) e

end Four

end Paper

#print axioms Paper.Four.meas
#print axioms Paper.Four.split
#print axioms Paper.Four.both
#print axioms Paper.Four.quarters
#print axioms Paper.Four.sizes
#print axioms Paper.Four.row_val
#print axioms Paper.Four.on_halves
#print axioms Paper.Four.measure_output
#print axioms Paper.Four.row_norm
#print axioms Paper.Four.values
#print axioms Paper.Four.row_bounds
#print axioms Paper.Four.contraction
