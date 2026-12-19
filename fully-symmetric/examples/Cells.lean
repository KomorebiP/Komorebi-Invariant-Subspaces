import Endpoint
open KomorebiLp MeasureTheory Filter Polynomial PositiveLebesgueTower PositiveWeakLimit
open scoped ENNReal Topology ComplexOrder
noncomputable section
open Beyond Set ContinuousLinearMap TopologicalSpace
open Beyond.Rearrange
namespace Paper
set_option maxHeartbeats 1600000

namespace Two

def mass (v : ℂ × ℂ) : ℝ := (‖v.1‖ + 2*‖v.2‖)/3
def height (v : ℂ × ℂ) : ℝ := max ‖v.1‖ ‖v.2‖

theorem weights (v : ℂ × ℂ) :
    mass (Worked.shift v) ≤ mass v / 2 ∧ height (Worked.shift v) ≤ height v ∧
    mass (Worked.adj v) ≤ mass v ∧ height (Worked.adj v) ≤ height v / 2 := by
  simp only [height,mass,Worked.shift,Worked.adj,norm_zero,norm_div,Complex.norm_ofNat]
  refine ⟨?_,max_le ?_ ?_,?_,max_le ?_ ?_⟩ <;>
    linarith [norm_nonneg v.1,norm_nonneg v.2,le_max_left ‖v.1‖ ‖v.2‖,le_max_right ‖v.1‖ ‖v.2‖]

theorem sharp :
    mass (Worked.shift Worked.x) / mass Worked.x = 1/2 ∧
    height (Worked.shift Worked.x) / height Worked.x = 1 ∧
    mass (Worked.adj Worked.g) / mass Worked.g = 1 ∧
    height (Worked.adj Worked.g) / height Worked.g = 1/2 ∧
    Worked.pair (0,3) (0,6) = 12 := by
  norm_num [mass,height,Worked.shift,Worked.adj,Worked.g,Worked.x,Worked.pair,norm_div,max_def]

def S : Op (ℂ × ℂ) := (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight ((1,0) : ℂ × ℂ)
def φ : (ℂ × ℂ) →L[ℂ] ℂ := (1/3:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ
def R (ε : ℂ) : Op (ℂ × ℂ) := S + ε • φ.smulRight Worked.x

theorem action (v : ℂ × ℂ) :
    S v = Worked.shift v ∧ φ v = Worked.pair v Worked.g := by
  simp [S,φ,Worked.shift,Worked.pair,Worked.g,smul_eq_mul]
  ring

theorem feedback (ε : ℂ) (v : ℂ × ℂ) : R ε v = Worked.P ε v := by
  rw [R,add_apply,smul_apply,smulRight_apply,(action v).1,(action v).2,smul_smul]
  rfl

theorem nil : S^2 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pow_two,mul_apply_eq_comp,(action v).1,(action _).1]
  rfl

theorem square (ε : ℂ) : R ε ^ 2 = (ε/3) • (1 : Op (ℂ × ℂ)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pow_two,mul_apply_eq_comp,feedback,feedback]
  exact (Worked.feedback ε v).2

theorem spec : spectralRadius ℂ S = 0 :=
  Decay.spectralRadius_eq_zero S (fun r hr => ⟨2,by decide,by rw [nil,norm_zero];positivity⟩)

theorem coefficients (k : ℕ) : φ ((S^k) Worked.x) = if k = 1 then 1/3 else 0 := by
  match k with
  | 0 =>
    rw [pow_zero,ite_eq_right (by decide : (0:ℕ) ≠ 1)]
    change φ Worked.x = 0
    exact (action Worked.x).2.trans Worked.moments.1
  | 1 =>
    rw [pow_one,ite_eq_left (show (1:ℕ) = 1 from rfl),(action _).1,(action _).2]
    exact Worked.moments.2.1
  | k+2 => rw [pow_add,nil,mul_zero,zero_apply,map_zero,ite_eq_right (by omega : k+2 ≠ 1)]

theorem transform (z : ℂ) : Transform.F S Worked.x φ z = z^2/3 := by
  rw [← (Transform.expansion S Worked.x φ spec z).tsum_eq,tsum_eq_single 1]
  · rw [coefficients,ite_eq_left rfl]
    ring
  · intro k hk
    rw [coefficients,ite_eq_right hk,mul_zero]

theorem spectrum_test (ε w : ℂ) (hw : w ≠ 0) :
    w ∈ spectrum ℂ (R ε) ↔ w^2 = ε/3 := by
  rw [R,Transform.roots S Worked.x φ spec hw,transform]
  field_simp
  constructor <;> intro h <;> linear_combination -h

theorem radius_sq {s : ℝ} (hs : 0 < s) : radius (R s)^2 = s/3 := by
  have hp (k : ℕ) : 0 ≤ φ ((S^k) Worked.x) := by
    rw [coefficients]
    split_ifs
    · exact div_nonneg zero_le_one (by norm_num)
    · exact le_rfl
  have h := radius_lower S Worked.x φ hp hs 1 (by rw [coefficients];norm_num)
  rw [coefficients] at h
  change s * (if (1:ℕ) = 1 then (1:ℂ)/3 else 0).re ≤ radius (R s)^2 at h
  norm_num at h
  have b := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) (R s) 2 (by decide)).trans
    (spectralRadius_le_nnnorm (𝕜 := ℂ) _)
  have u := ENNReal.toReal_mono ENNReal.coe_ne_top b
  rw [ENNReal.toReal_pow,ENNReal.coe_toReal] at u
  change radius (R s)^2 ≤ ‖R s^2‖ at u
  rw [square,norm_smul,norm_one,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs,Complex.norm_ofNat] at u
  exact le_antisymm u (by linarith)
end Two

namespace Words
abbrev Word := Fin 4 → Bool
def bad (e : Word → ℝ) := Finset.univ.filter (fun w => 1/8 < e w)

theorem count : Fintype.card Word = 16 := by simp [Word]

theorem bound (e : Word → ℝ) (he : ∀ w, 0 ≤ e w)
    (h : ∑ w, e w ≤ 16/64) : (bad e).card ≤ 2 := by
  have hm : ∑ _w ∈ bad e, (1/8:ℝ) ≤ 16/64 := by
    refine (Finset.sum_le_sum (s := bad e) (g := e) ?_).trans ?_
    · exact fun w hw => (Finset.mem_filter.mp hw).2.le
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => he w)).trans h
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  have u : ((bad e).card:ℝ) ≤ 2 := by linarith
  exact_mod_cast u

theorem common (e f : Word → ℝ) (he : ∀ w, 0 ≤ e w) (hf : ∀ w, 0 ≤ f w)
    (a : ∑ w, e w ≤ 16/64) (b : ∑ w, f w ≤ 16/64) :
    ∃ u : Finset Word, 12 ≤ u.card ∧ ∀ w ∈ u, e w ≤ 1/8 ∧ f w ≤ 1/8 := by
  refine ⟨Finset.univ \ (bad e ∪ bad f),?_,?_⟩
  · have t := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (bad e ∪ bad f))
    rw [Finset.card_univ,count] at t
    have s := (Finset.card_union_le (bad e) (bad f)).trans (Nat.add_le_add (bound e he a) (bound f hf b))
    omega
  · intro w hw
    simpa [bad,not_or] using (Finset.mem_sdiff.mp hw).2
end Words

theorem third {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E]
    {T : Op E} (hT : ‖T‖ ≤ 1) (B : E →L[ℂ] F →L[ℂ] ℂ) (x : E) (y : F)
    (pos : ∀ k : ℕ, 0 ≤ B ((T^k) x) y) :
    (B ((T^3) x) y).re / 8 ≤ (B (improve T x) y).re := by
  let φ := B.flip y
  have h₀ : HasSum (fun j : ℕ => half T ^ (j+1)) (improve T) := by
    simpa only [pow_succ',improve,geom] using (geom_sum hT).hasSum.mul_left (half T)
  have hs := Complex.reCLM.hasSum (φ.hasSum ((ContinuousLinearMap.apply ℂ E x).hasSum h₀))
  let b (j : ℕ) := (B ((half T ^ (j+1)) x) y).re
  have hsb : HasSum b (B (improve T x) y).re := hs
  have hb (j : ℕ) : b j = (2:ℝ)⁻¹ ^ (j+1) * (B ((T^(j+1)) x) y).re := by
    change (φ ((half T ^ (j+1)) x)).re = _ * (φ _).re
    rw [half,smul_pow,smul_apply,map_smul,smul_eq_mul]
    rw [show ((2:ℂ)⁻¹)^(j+1) = (((2:ℝ)⁻¹ ^ (j+1) : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

  rw [← hsb.tsum_eq]
  refine le_trans ?_ (hsb.summable.le_tsum 2 (fun n _ => by
    rw [hb]; exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (pos _)).1))
  rw [hb]
  norm_num
  linarith

end Paper

#print axioms Paper.Two.weights
#print axioms Paper.Two.sharp
#print axioms Paper.Two.action
#print axioms Paper.Two.feedback
#print axioms Paper.Two.nil
#print axioms Paper.Two.square
#print axioms Paper.Two.spec
#print axioms Paper.Two.coefficients
#print axioms Paper.Two.transform
#print axioms Paper.Two.spectrum_test
#print axioms Paper.Two.radius_sq
#print axioms Paper.Words.count
#print axioms Paper.Words.bound
#print axioms Paper.Words.common
#print axioms Paper.third
