import FourBase
open KomorebiLp MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder
noncomputable section
open Beyond Set ContinuousLinearMap TopologicalSpace
open Beyond.Rearrange
namespace Paper
set_option maxHeartbeats 1600000

namespace Four
open Beyond.Band

def tab {V : Type} (a b c d : V) (x : ℝ) :=
  if x ≤ 1/4 then a else if x ≤ 1/2 then b else if x ≤ 3/4 then c else d

theorem tab_int {V : Type} [NormedAddCommGroup V] (a b c d : V) :
    Integrable (tab a b c d) μ := by
  have iteI (r : ℝ) (v : V) {u : ℝ → V} (h : Integrable u μ) :
      Integrable (fun t => if t ≤ r then v else u t) μ := by
    refine (((integrable_const (μ := μ) v).indicator
      (measurableSet_Iic (a := r))).add (h.indicator (measurableSet_Iic (a := r)).compl)).congr ?_
    filter_upwards with x
    by_cases he : x ≤ r
    · rw [Pi.add_apply,indicator_of_mem (show x ∈ Iic r from he),
        indicator_of_notMem (show x ∉ (Iic r)ᶜ from fun h => h he),add_zero,ite_eq_left he]
    · rw [Pi.add_apply,indicator_of_notMem (show x ∉ Iic r from he),
        indicator_of_mem (show x ∈ (Iic r)ᶜ from he),zero_add,ite_eq_right he]
  exact iteI (1/4) a (iteI (1/2) b (iteI (3/4) c (integrable_const d)))

def step (a b c d : ℂ) : Lo := (memLp_one_iff_integrable.mpr (tab_int a b c d)).toLp _
theorem step_val (a b c d : ℂ) : step a b c d =ᵐ[μ] tab a b c d := MemLp.coeFn_toLp _

theorem cells {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (a b c d : V) :
    (∫ t in J₁, tab a b c d t ∂μ) = (1/4:ℝ) • a ∧
    (∫ t in J₂, tab a b c d t ∂μ) = (1/4:ℝ) • b ∧
    (∫ t in J₃, tab a b c d t ∂μ) = (1/4:ℝ) • c ∧
    (∫ t in J₄, tab a b c d t ∂μ) = (1/4:ℝ) • d := by
  have main (s : Set ℝ) (hs : MeasurableSet s) (hm : μ.real s = 1/4) (v : V)
      (hv : ∀ t ∈ s, tab a b c d t = v) :
      (∫ t in s, tab a b c d t ∂μ) = (1/4:ℝ) • v := by
    rw [setIntegral_congr_fun hs (show EqOn (tab a b c d) (fun _ => v) s from hv),
      setIntegral_const,hm]
  refine ⟨main _ measurableSet_Ioc sizes.1 _ ?_, main _ measurableSet_Ioc sizes.2.1 _ ?_,
    main _ measurableSet_Ioc sizes.2.2.1 _ ?_, main _ measurableSet_Ioc sizes.2.2.2.1 _ ?_⟩
  all_goals
    rintro t ⟨h₁,h₂⟩
    unfold tab
    split_ifs <;> first | rfl | linarith

theorem total {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (a b c d : V) :
    (∫ t, tab a b c d t ∂μ) =
      ((1/4:ℝ) • a + (1/4:ℝ) • b) + ((1/4:ℝ) • c + (1/4:ℝ) • d) := by
  obtain ⟨ha,hb,hc,hd⟩ := cells a b c d
  rw [quarters (tab_int _ _ _ _),ha,hb,hc,hd]

def f := step 3 2 2 1
def g := step 1 1 2 2

theorem output : lo f = 3/2 ∧ hi f = 5/2 ∧ A f = step (3/2) (3/2) (5/2) (5/2) := by
  obtain ⟨a,b,c,d⟩ := cells (3:ℂ) 2 2 1
  have h (s : Set ℝ) (hs : MeasurableSet s) :
      row s hs f = ∫ t in s, tab (3:ℂ) 2 2 1 t ∂μ := by
    rw [row_val,f,integral_congr_ae (ae_restrict_of_ae (step_val 3 2 2 1))]
  have ev : lo f = 3/2 ∧ hi f = 5/2 := by
    rw [(values f).1,(values f).2,q₁,q₂,q₃,q₄,h,h,h,h,a,b,c,d]
    norm_num [Complex.real_smul]
  refine ⟨ev.1,ev.2,Lp.ext ?_⟩
  have hu : A f =ᵐ[μ] fun t => if t ≤ 1/2 then lo f else hi f :=
    (down_eq _).trans (on_halves f)
  filter_upwards [hu,step_val (3/2) (3/2) (5/2) (5/2)] with t ht hs
  rw [ht,hs,ev.1,ev.2,tab]
  split_ifs <;> first | rfl | linarith

theorem f_norm : (fun t => ‖f t‖) =ᵐ[μ] tab (3:ℝ) 2 2 1 := by
  filter_upwards [step_val 3 2 2 1] with t ht
  rw [f,ht]
  unfold tab
  split_ifs <;> norm_num

theorem at_half : H f (1/2) = 5/4 ∧ ‖f‖ = 2 := by
  have h : excess f 2 = 1/4 := by
    have h₁ : (fun t => max (‖f t‖-2) 0) =ᵐ[μ] tab (1:ℝ) 0 0 0 := by
      filter_upwards [f_norm] with x hx
      rw [hx]
      unfold tab
      split_ifs <;> norm_num
    rw [excess,integral_congr_ae h₁,total]
    norm_num
  have h₂ := set_le f D
  have hx := cells (3:ℝ) 2 2 1
  rw [sizes.2.2.2.2.1,integral_congr_ae (ae_restrict_of_ae f_norm),
    split (tab_int _ _ _ _) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1/2),
    hx.1,hx.2.1] at h₂
  norm_num at h₂
  constructor
  · linarith [height_le f (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 2)]
  · rw [L1.norm_eq_integral_norm,integral_congr_ae f_norm,total]
    norm_num

theorem pairings :
    (∫ t, f t * g t ∂μ) = 11/4 ∧ (∫ t, A f t * g t ∂μ) = 13/4 ∧
    pairedMass (A f) g = ENNReal.ofReal (13/4) := by
  have h₁ : (fun t => f t * g t) =ᵐ[μ] tab (3:ℂ) 2 4 2 := by
    filter_upwards [step_val 3 2 2 1,step_val 1 1 2 2] with t ht hs
    rw [f,g,ht,hs]; unfold tab;split_ifs <;> norm_num
  have h₂ : (fun t => A f t * g t) =ᵐ[μ] tab (3/2:ℂ) (3/2) 5 5 := by
    rw [output.2.2]
    filter_upwards [step_val (3/2) (3/2) (5/2) (5/2),step_val 1 1 2 2] with t ht hs
    rw [g,ht,hs]; unfold tab;split_ifs <;> norm_num
  have h₃ : (fun t => ‖A f t * g t‖) =ᵐ[μ] tab (3/2:ℝ) (3/2) 5 5 := by
    filter_upwards [h₂] with t ht
    rw [ht]; unfold tab;split_ifs <;> norm_num [norm_div]
  have i := (tab_int _ _ _ _).congr h₂.symm
  rw [integral_congr_ae h₁, integral_congr_ae h₂, pairedMass,
    ← ofReal_integral_norm_eq_lintegral_enorm i,integral_congr_ae h₃,total,total,total]
  norm_num [Complex.real_smul]

theorem sharp_value : J f g = ENNReal.ofReal (13/4) := by
  refine le_antisymm ?_ (pairings.2.2 ▸ upper contraction f g)
  apply least
  intro L hL _
  let y := L f
  have he : (fun t => ‖y t * g t‖) =ᵐ[μ] fun t => ‖y t‖ + E.indicator (fun u => ‖y u‖) t := by
    filter_upwards [Example.ae_window,step_val 1 1 2 2] with t ht hg
    rw [norm_mul,g,hg]
    by_cases h : t ≤ 1/2
    · rw [indicator_of_notMem (show t ∉ E from fun e => not_lt.mpr h e.1)]
      unfold tab
      rw [ite_eq_left h]
      split_ifs <;> simp
    · rw [indicator_of_mem (show t ∈ E from ⟨lt_of_not_ge h,ht.2.le⟩)]
      unfold tab
      rw [ite_eq_right h,ite_eq_right (show ¬ t ≤ 1/4 from by linarith)]
      split_ifs <;> norm_num <;> ring
  have hv := ((Lp.memLp y).integrable le_rfl).norm
  have hi : Integrable (fun t => y t * g t) μ := by
    apply (integrable_norm_iff ((Lp.stronglyMeasurable y).mul (Lp.stronglyMeasurable g)).aestronglyMeasurable).mp
    exact (hv.add (hv.indicator measurableSet_Ioc)).congr he.symm
  refine (mass_iff (L f) g (by norm_num : (0:ℝ) ≤ 13/4)).mpr ⟨hi,?_⟩
  rw [integral_congr_ae he,integral_add hv (hv.indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc,← L1.norm_eq_integral_norm]
  have h := set_le y E
  rw [sizes.2.2.2.2.2] at h
  have h₁ : H y (1/2) ≤ 5/4 := (ball_major hL f _ (by constructor <;> norm_num)).trans_eq at_half.1
  have h₂ : ‖y‖ ≤ 2 := (L.le_opNorm f).trans (by rw [at_half.2];linarith [hL.1])
  linarith

theorem positive {v : Lo} (h : ∀ᵐ t ∂μ, 0 ≤ v t) : ∀ᵐ t ∂μ, 0 ≤ A v t := by
  have ho : A v =ᵐ[μ] fun t => if t ≤ 1/2 then lo v else hi v :=
    (down_eq _).trans (on_halves v)
  have b (s : Set ℝ) (hs : MeasurableSet s) : 0 ≤ row s hs v := by
    rw [row_val]
    exact integral_nonneg_of_ae (ae_restrict_of_ae h)
  filter_upwards [ho] with t ht
  rw [ht,(values v).1,(values v).2]
  split_ifs
  · exact add_nonneg (add_nonneg (b _ _) (b _ _)) (mul_nonneg (by norm_num) (b _ _))
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (b _ _)) (b _ _)) (b _ _)

theorem preserves (v : Lo) : (∫ t, A v t ∂μ) = ∫ t, v t ∂μ := by
  have ho : A v =ᵐ[μ] fun t => if t ≤ 1/2 then lo v else hi v :=
    (down_eq _).trans (on_halves v)
  have he : A v =ᵐ[μ] tab (lo v) (lo v) (hi v) (hi v) := by
    filter_upwards [ho] with t ht
    rw [ht,tab]
    split_ifs <;> first | rfl | linarith
  rw [integral_congr_ae he,total,quarters ((Lp.memLp v).integrable le_rfl),
    (values v).1,(values v).2,q₁,q₂,q₃,q₄]
  simp only [row_val,Complex.real_smul]
  push_cast
  ring
end Four

end Paper

#print axioms Paper.Four.tab_int
#print axioms Paper.Four.step_val
#print axioms Paper.Four.cells
#print axioms Paper.Four.total
#print axioms Paper.Four.output
#print axioms Paper.Four.f_norm
#print axioms Paper.Four.at_half
#print axioms Paper.Four.pairings
#print axioms Paper.Four.sharp_value
#print axioms Paper.Four.positive
#print axioms Paper.Four.preserves
