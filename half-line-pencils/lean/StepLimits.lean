module
public import CutRefinement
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

/-- The entries match on the whole padded array. -/
def Paired (A B : Op Space) := ∀ i j, A (atom j) i = B (atom i) j

theorem paired_repeat {A B : Op Space} (h : Paired A B) (hd : 0 < d) :
    Paired (repeatOp d A) (repeatOp d B) := by
  intro i j
  rw [repeat_at,repeat_at,chunk_atom hd,chunk_atom hd,slot,slot]
  by_cases e : i/d = j/d
  · rw [ite_eq_left e,ite_eq_left e.symm,h]
  · rw [ite_eq_right e,ite_eq_right (Ne.symm e),map_zero,map_zero]
    rfl

theorem box_iff {i k : ℕ} (hd : 0 < d) : i < k*d ↔ i/d < k :=
  (Nat.div_lt_iff_lt_mul hd).symm

theorem paired_blocks {A B : Op Space} (h : Paired A B) (hd : 0 < d) (k : ℕ) :
    Paired (chop (k*d) * repeatOp d A) (chop (k*d) * repeatOp d B) := by
  intro i j
  rw [mul_apply_eq_comp,mul_apply_eq_comp,chop_at,chop_at]
  simp only [box_iff hd]
  by_cases he : i/d = j/d
  · rw [he,paired_repeat h hd i j]
  · rw [repeat_at,repeat_at,chunk_atom hd,chunk_atom hd,slot,slot,ite_eq_right he,
      ite_eq_right (Ne.symm he),map_zero,map_zero]
    split_ifs <;> rfl

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


def dualCut (n : ℕ) := flip (widthAt r p n) (p n).a

theorem dual_inside (n : ℕ) (x : Space) : Inside (widthAt r p n) (dualCut r p n x) := by
  intro i hi
  rw [dualCut,flip_eval,ite_eq_right (not_lt_of_ge hi)]

theorem paired_cut (n : ℕ) : Paired (p n).a (dualCut r p n) := by
  intro i j
  by_cases hj : j < widthAt r p n
  · by_cases hi : i < widthAt r p n
    · exact (flip_atom _ _ _ hi hj).symm
    rw [acts_inside r p n _ i (le_of_not_gt hi),dualCut,flip_eval,ite_eq_left hj]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have ne : k ≠ i := (lt_of_lt_of_le (Finset.mem_range.mp hk) (le_of_not_gt hi)).ne
    rw [show atom i k = 0 from ite_eq_right ne,mul_zero]
  rw [dual_inside r p n _ j (le_of_not_gt hj)]
  have h : (p n).a (atom j) = (p n).a 0 := by
    apply cut_depends (p n).link.masses
    intro k hk
    have hkj : k ≠ j := (lt_of_lt_of_le hk (le_of_not_gt hj)).ne
    exact ite_eq_right hkj
  rw [h,map_zero]
  rfl

theorem paired_advance (n : ℕ) {A B : Op Space} (h : Paired A B) :
    Paired (advance r p n A) (advance r p n B) := by
  obtain ⟨k,hk⟩ := next_blocks r p n
  rw [advance,advance,hk]
  exact paired_blocks h ((p n).link.c.pos.trans (p n).link.step.data.larger) k

theorem paired_tower {n m : ℕ} (h : n ≤ m) {A B : Op Space} (he : Paired A B) :
    Paired (tower r p n A m) (tower r p n B m) := by
  induction m, h using Nat.le_induction with
  | base => rw [base,base];exact he
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p h]
    exact paired_advance r p m ih

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem dual_depends (n : ℕ) {x y : Space} (h : ∀ i < widthAt r p n, x i = y i) :
    dualCut r p n x = dualCut r p n y := by
  ext j
  rw [dualCut,flip_eval,flip_eval]
  split
  · exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  · rfl

theorem repeated_dual_depends (n : ℕ) {x y : Space} (h : ∀ i < widthAt r p (n+1), x i = y i) :
    advance r p n (dualCut r p n) x = advance r p n (dualCut r p n) y := by
  obtain ⟨k,hk⟩ := next_blocks r p n
  have hd := (p n).link.step.data.larger
  have hp := (p n).link.c.pos.trans hd
  ext i
  rw [advance,mul_apply_eq_comp,mul_apply_eq_comp,chop_at,chop_at]
  split
  next hi =>
    rw [hk,box_iff hp] at hi
    have he : dualCut r p n (chunk (p n).link.d x (i/(p n).link.d)) =
        dualCut r p n (chunk (p n).link.d y (i/(p n).link.d)) := by
      apply dual_depends
      intro j hj
      have hj' := hj.trans hd
      have le := Nat.mul_le_mul_right (p n).link.d hi
      rw [Nat.succ_mul] at le
      rw [chunk_at,chunk_at,h _ (by rw [hk];omega)]
    rw [repeat_at,repeat_at,he]
  · rfl

theorem full_dual (n : ℕ) :
    advance r p n (dualCut r p n) =
      flip (widthAt r p (n+1)) (advance r p n (p n).a) := by
  ext x j
  rw [flip_eval]
  split
  next hj =>
    let l := widthAt r p (n+1)
    have e := repeated_dual_depends r p n (x := x) (y := chop l x)
      (fun i hi => by rw [chop_at,ite_eq_left hi])
    have z : Inside l (chop l x) := fun i hi => ite_eq_right (not_lt_of_ge hi)
    rw [e,finite_expand z,map_sum]
    simp only [map_smul]
    change atRow j (∑ i ∈ Finset.range l, chop l x i • advance r p n (dualCut r p n) (atom i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul,smul_eq_mul,chop_at,ite_eq_left (Finset.mem_range.mp hi),mul_comm,
      paired_advance r p n (paired_cut r p n) i j]
    rfl
  · exact advance_inside r p n _ _ _ (by omega)

theorem adjacent_dual (n : ℕ) :
    ‖dualCut r p (n+1) - advance r p n (dualCut r p n)‖ ≤ θ (r.a n).state n := by
  rw [full_dual,dualCut,flip_sub]
  have hp := (positive_charge n (r.a n).state.pos).le
  apply flip_norm hp
  intro j
  obtain ⟨b,hb,_,hc⟩ := (p n).link.bounds.1
  have he := (represents (r.a (n+1)).state.o).sub (repeat_acts (p n).a (p n).link.d)
  refine le_trans ?_ ((hc.2 j (widthAt r p (n+1))).trans
    (hb.trans (p n).selection.poly.2.1).le)
  apply Finset.sum_le_sum
  intro i hi
  rw [cut_of_model r p (n+1),advance,sub_apply,BoundedContinuousFunction.sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,chop_at,chop_at,ite_eq_left (Finset.mem_range.mp hi),
    ite_eq_left (Finset.mem_range.mp hi)]
  exact le_of_eq (congrArg norm (congrFun (he (atom j)) i))

theorem tower_dual_gap {n m : ℕ} (h : n+1 ≤ m) :
    ‖tower r p (n+1) (dualCut r p (n+1)) m - tower r p n (dualCut r p n) m‖ ≤ θ (r.a n).state n := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [base,raise_at r p le_rfl,base]
    exact adjacent_dual r p n
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p (Nat.le_of_succ_le h),← advance_sub]
    exact (advance_norm r p m _).trans ih

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem Paired.sub {A B C D : Op Space} (h₁ : Paired A B) (h₂ : Paired C D) :
    Paired (A-C) (B-D) := by
  intro i j
  change A (atom j) i - C (atom j) i = B (atom i) j - D (atom i) j
  rw [h₁ i j,h₂ i j]

theorem Paired.symm {A B : Op Space} (h : Paired A B) : Paired B A :=
  fun i j => (h j i).symm

theorem paired_mass {n : ℕ} {A B : Op Space} (h : Paired A B) (hb : ‖B‖ ≤ M)
    {x : Space} (hx : Inside (widthAt r p n) x) :
    (∫ t, ‖stepFunction r p n (A x) t‖) ≤ M * ∫ t, ‖stepFunction r p n x t‖ := by
  have le : size₁ (widthAt r p n) (A x) ≤ M * size₁ (widthAt r p n) x := by
    refine action_size A (fun j _ => ?_) hx
    unfold size₁
    simp_rw [show ∀ i, A (atom j) i = B (atom i) j from fun i => h i j]
    exact (row_norm B j _).trans hb
  rw [norm_integral,norm_integral,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left le (by positivity)

def transAct (n : ℕ) := act r p n (dualCut r p n)

theorem mass_gap (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) :
    (∫ t, ‖stageAct r p (n+1) f t - stageAct r p n f t‖) ≤
      θ (r.a n).state n * (∫ t, ‖f t‖) ∧
    (∫ t, ‖transAct r p (n+1) f t - transAct r p n f t‖) ≤
      θ (r.a n).state n * (∫ t, ‖f t‖) := by
  obtain ⟨m,hm⟩ := hf
  let l := max (n+1) m
  have h : n+1 ≤ l := le_max_left _ _
  have h' := Nat.le_of_succ_le h
  have hi := SimpleAt.later r p hm (le_max_right (n+1) m)
  have he := (paired_tower r p h (paired_cut r p (n+1))).sub
    (paired_tower r p h' (paired_cut r p n))
  rw [stageAct,stageAct,transAct,transAct,act_at r p h (acts_inside r p (n+1)) hi,
    act_at r p h' (acts_inside r p n) hi,act_at r p h (dual_inside r p (n+1)) hi,
    act_at r p h' (dual_inside r p n) hi]
  obtain ⟨x,hx,rfl⟩ := hi
  have hs : sample r p l (stepFunction r p (max (n+1) m) x) = x :=
    sample_step r p _ hx
  simp only [liftFn,hs]
  simp only [← Pi.sub_apply,← step_sub]
  exact ⟨paired_mass r p he (tower_dual_gap r p h) hx,paired_mass r p he.symm (tower_gap r p h) hx⟩

theorem stage_transpose (n : ℕ) {f g : ℝ → ℂ} (hf : Dyadic r p f) (hg : Dyadic r p g) :
    (∫ t, stageAct r p n f t * g t) = ∫ t, f t * transAct r p n g t := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  let m := max n (max i j)
  have h : n ≤ m := le_max_left _ _
  obtain ⟨x,hx,rfl⟩ := SimpleAt.later r p hi (show i ≤ m by unfold m;omega)
  obtain ⟨y,hy,rfl⟩ := SimpleAt.later r p hj (show j ≤ m by unfold m;omega)
  let A := tower r p n (p n).a m
  let B := tower r p n (dualCut r p n) m
  have he : Paired A B := paired_tower r p h (paired_cut r p n)
  have eq : flip (widthAt r p m) A y = B y := by
    ext k
    rw [flip_eval]
    split
    next hk =>
      conv_rhs => rw [finite_expand hy,map_sum]
      symm
      simp only [map_smul]
      change atRow k (∑ i ∈ Finset.range (widthAt r p m), y i • B (atom i)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul,smul_eq_mul,he l k,mul_comm]; rfl
    · exact (tower_inside r p h (dual_inside r p n) y k (by omega)).symm
  have e := transpose_lift r p m A (f := stepFunction r p m x) (g := stepFunction r p m y)
    (fun _ _ => (step_integrable r p m x).integrableOn)
    (fun _ _ => (step_integrable r p m y).integrableOn)
  rw [stageAct,transAct,act_at r p h (acts_inside r p n) ⟨x,hx,rfl⟩,
    act_at r p h (dual_inside r p n) ⟨y,hy,rfl⟩]
  simp only [liftFn,sample_step r p m hx,sample_step r p m hy,eq] at e ⊢
  exact e

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem dual_gap (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M)
    (t : ℝ) : ‖transAct r p (n+1) f t - transAct r p n f t‖ ≤ θ (r.a n).state n * M := by
  obtain ⟨m,hm⟩ := hf
  let l := max (n+1) m
  have h : n+1 ≤ l := le_max_left _ _
  have hi := SimpleAt.later r p hm (le_max_right (n+1) m)
  let x := sample r p l f
  let A := tower r p (n+1) (dualCut r p (n+1)) l
  let B := tower r p n (dualCut r p n) l
  rw [transAct,transAct,act_at r p h (dual_inside r p (n+1)) hi,
    act_at r p (Nat.le_of_succ_le h) (dual_inside r p n) hi,liftFn,liftFn,
    ← Pi.sub_apply,← step_sub]
  exact (step_bound r p l ((A-B) x) t).trans (((A-B).le_opNorm x).trans
    (mul_le_mul (tower_dual_gap r p h) (sample_bound r p l hb) (norm_nonneg _)
      (positive_charge n (r.a n).state.pos).le))

theorem dual_limit {f : ℝ → ℂ} (hf : Dyadic r p f) {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M) :
    ∃ g : ℝ → ℂ, (∀ t, Tendsto (fun n => transAct r p n f t) atTop (𝓝 (g t))) ∧
      ∀ n t, ‖transAct r p n f t - g t‖ ≤ M * (1/2:ℝ)^n / (1-1/2) := by
  have hn := (norm_nonneg _).trans (hb 0)
  have hd (t : ℝ) (n : ℕ) : dist (transAct r p n f t) (transAct r p (n+1) f t) ≤ M*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm,mul_comm M]
    exact (dual_gap r p n hf hb t).trans (mul_le_mul_of_nonneg_right (theta_le _ _) hn)
  have ht (t : ℝ) : ∃ y, Tendsto (fun n => transAct r p n f t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) M (by norm_num) (hd t))
  choose g hg using ht
  refine ⟨g,hg,fun n t => ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto (1/2) M (by norm_num) (hd t) (hg t) n


theorem Dyadic.integrable {f : ℝ → ℂ} (hf : Dyadic r p f) : Integrable f volume := by
  obtain ⟨n,x,_,rfl⟩ := hf
  exact step_integrable r p n x

theorem dual_invariant (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) :
    Dyadic r p (transAct r p n f) := by
  obtain ⟨m,hm⟩ := hf
  let l := max n m
  have h : n ≤ l := le_max_left _ _
  have hi := SimpleAt.later r p hm (le_max_right n m)
  rw [transAct,act_at r p h (dual_inside r p n) hi]
  exact ⟨l,_,tower_inside r p h (dual_inside r p n) (sample r p l f),rfl⟩

theorem mass_limit {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {D : ℝ} (hd : 0 ≤ D)
    (hint : ∀ n, Integrable (F n) volume)
    (hu : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (g t)))
    (h : ∀ n, (∫ t, ‖F (n+1) t - F n t‖) ≤ (1/2:ℝ)^n * D) :
    Integrable g volume ∧ ∀ n, (∫ t, ‖g t - F n t‖) ≤ 2*(1/2:ℝ)^n * D := by
  have tail {n m : ℕ} (hm : n ≤ m) :
      (∫ t, ‖(F m - F n) t‖) + 2*(1/2:ℝ)^m * D ≤ 2*(1/2:ℝ)^n * D := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have h₁ := ((hint (m+1)).sub (hint m)).norm
      have h₂ := ((hint m).sub (hint n)).norm
      have ht := integral_mono ((hint (m+1)).sub (hint n)).norm (h₁.add h₂)
        (fun t => norm_sub_le_norm_sub_add_norm_sub (F (m+1) t) (F m t) (F n t))
      simp only [Pi.add_apply] at ht
      rw [integral_add h₁ h₂] at ht
      have hb : (∫ t, ‖(F (m+1) - F m) t‖) ≤ (1/2:ℝ)^m * D := h m
      rw [pow_succ]
      linarith
  have hi (n : ℕ) : Integrable (g - F n) volume ∧
      (∫ t, ‖(g - F n) t‖) ≤ 2*(1/2:ℝ)^n * D := by
    refine limit_mass (f := fun m => F m - F n) (by positivity)
      (fun m => (hint m).sub (hint n)) (fun t => (hu t).sub tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (le_add_of_nonneg_right (by positivity)).trans (tail hm)
  exact ⟨by simpa using (hi 0).1.add (hint 0),fun n => (hi n).2⟩

theorem limits_on_steps {f : ℝ → ℂ} (hf : Dyadic r p f) (hb : ∀ t, ‖f t‖ ≤ M) :
    ∃ g h : ℝ → ℂ, Integrable g volume ∧ Integrable h volume ∧
      (∀ n t, ‖stageAct r p n f t - g t‖ ≤ M * (1/2:ℝ)^n / (1-1/2)) ∧
      (∀ n t, ‖transAct r p n f t - h t‖ ≤ M * (1/2:ℝ)^n / (1-1/2)) ∧
      (∀ n, (∫ t, ‖g t - stageAct r p n f t‖) ≤ 2*(1/2:ℝ)^n * ∫ t, ‖f t‖) ∧
      (∀ n, (∫ t, ‖h t - transAct r p n f t‖) ≤ 2*(1/2:ℝ)^n * ∫ t, ‖f t‖) := by
  obtain ⟨g,hg,hg'⟩ := stage_limit r p hf hb
  obtain ⟨h,hh,hh'⟩ := dual_limit r p hf hb
  have hn : 0 ≤ ∫ t, ‖f t‖ := integral_nonneg fun _ => norm_nonneg _
  have he (n) := mul_le_mul_of_nonneg_right (theta_le (r.a n).state n) hn
  have a := mass_limit hn (fun n => Dyadic.integrable r p (invariant r p n hf)) hg
    (fun n => (mass_gap r p n hf).1.trans (he n))
  have b := mass_limit hn (fun n => Dyadic.integrable r p (dual_invariant r p n hf)) hh
    (fun n => (mass_gap r p n hf).2.trans (he n))
  exact ⟨g,h,a.1,b.1,hg',hh',a.2,b.2⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
