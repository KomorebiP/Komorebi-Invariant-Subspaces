module
public import IntegralRun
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


def copyAt (n : ℕ) (x : Space) : Space :=
  embed (dup r p n x) ‖x‖ fun i => by
    have h := (p n).height
    change ‖(slot 0 x + slot (p n).link.H x) (i/(p n).link.d) (i%(p n).link.d)‖ ≤ ‖x‖
    rw [Pi.add_apply,slot,slot]
    split_ifs <;> first | omega | simp [BoundedContinuousFunction.norm_coe_le_norm]

theorem copy_inside (n : ℕ) {x : Space} (hx : Inside (widthAt r p n) x) :
    Inside (widthAt r p (n+1)) (copyAt r p n x) := by
  intro i hi
  have h := offset_le r p n
  exact dup_zero r p n hx i (by omega) (by intros;omega)

theorem copy_step (n : ℕ) {x : Space} (h : Inside (widthAt r p n) x) :
    stepFunction r p (n+1) (copyAt r p n x) = stepFunction r p n x :=
  same_function r p n h rfl

theorem unpack_copy (n : ℕ) {x : Space} (h : Inside (widthAt r p n) x) :
    chunk (p n).link.d (copyAt r p n x) = slot 0 x + slot (p n).link.H x := by
  change chunk _ (flat (p n).link.d (slot 0 x + slot (p n).link.H x)) = _
  refine chunk_flat ?_
  intro j i hi
  have hz := h i ((p n).link.step.data.larger.le.trans hi)
  rw [Pi.add_apply,BoundedContinuousFunction.add_apply,slot,slot]
  split_ifs <;> simp [hz]

theorem repeat_copy (n : ℕ) (A : Op Space) {x : Space} (hx : Inside (widthAt r p n) x) :
    repeatOp (p n).link.d A (copyAt r p n x) = copyAt r p n (A x) := by
  ext i
  rw [repeat_at,unpack_copy r p n hx,Pi.add_apply,map_add]
  let j := i/(p n).link.d
  let k := i%(p n).link.d
  change (A (slot 0 x j) + A (slot (p n).link.H x j)) k =
    (slot 0 (A x) + slot (p n).link.H (A x)) j k
  rw [Pi.add_apply]
  simp only [slot,apply_ite A,map_zero]

theorem next_blocks (n : ℕ) : ∃ k, widthAt r p (n+1) = k * (p n).link.d := by
  obtain ⟨k,hk⟩ := (p (n+1)).link.mult
  refine ⟨k+1,?_⟩
  rw [Nat.mul_comm]
  exact hk.trans (congrArg (fun o : Old Ω => o.p * (k+1)) (p n).link.same)

end Budget.Cells

namespace Budget.Cells

def chop (m : ℕ) : Op Space :=
  let bd (x : Space) (i : ℕ) : ‖if i < m then x i else 0‖ ≤ ‖x‖ := by
    split
    · exact x.norm_coe_le_norm _
    · rw [norm_zero];exact norm_nonneg _
  let P : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        change (if i < m then x i + y i else 0) =
          (if i < m then x i else 0) + (if i < m then y i else 0)
        split <;> simp
      map_smul' := by
        intro z x
        ext i
        change (if i < m then z*x i else 0) = z * (if i < m then x i else 0)
        split <;> simp }
  P.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (bd x))

theorem chop_at (m : ℕ) (x : Space) (i : ℕ) :
    chop m x i = if i < m then x i else 0 := rfl

theorem chop_norm (m : ℕ) : ‖chop m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun i => ?_
  rw [chop_at]
  split
  · exact x.norm_coe_le_norm _
  · rw [norm_zero];exact norm_nonneg _

theorem chop_id {m : ℕ} {x : Space} (h : Inside m x) : chop m x = x := by
  ext i
  rw [chop_at]
  split
  · rfl
  · exact (h i (by omega)).symm

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


def advance (n : ℕ) (A : Op Space) :=
  chop (widthAt r p (n+1)) * repeatOp (p n).link.d A

theorem advance_inside (n : ℕ) (A : Op Space) (x : Space) :
    Inside (widthAt r p (n+1)) (advance r p n A x) := by
  intro i hi
  rw [advance,mul_apply_eq_comp,chop_at,ite_eq_right (not_lt_of_ge hi)]

theorem advance_norm (n : ℕ) (A : Op Space) : ‖advance r p n A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (chop_norm _)).trans
    (repeat_norm _ _))

theorem advance_sub (n : ℕ) (A B : Op Space) :
    advance r p n (A - B) = advance r p n A - advance r p n B := by
  have h : repeatOp (p n).link.d (A-B) =
      repeatOp (p n).link.d A - repeatOp (p n).link.d B := by
    ext x i
    rfl
  rw [advance,advance,advance,h,mul_sub]

theorem advance_copy (n : ℕ) {A : Op Space} (ha : ∀ y, Inside (widthAt r p n) (A y))
    {x : Space} (hx : Inside (widthAt r p n) x) :
    advance r p n A (copyAt r p n x) = copyAt r p n (A x) := by
  rw [advance,mul_apply_eq_comp,repeat_copy r p n A hx,chop_id (copy_inside r p n (ha x))]

theorem cut_of_model (n : ℕ) :
    (p n).a = chop (widthAt r p n) * operator (r.a n).state.o := by
  ext x i
  rw [Visit.a,cut_entry _ (p n).link.oldP (p n).link.oldU (p n).link.masses,
    mul_apply_eq_comp,chop_at,represents]
  rfl

theorem adjacent (n : ℕ) :
    ‖(p (n+1)).a - advance r p n (p n).a‖ ≤ θ (r.a n).state n := by
  rw [cut_of_model r p (n+1),advance,← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (chop_norm _)).trans
    ((p n).first.trans (p n).selection.poly.2.1).le)

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


/-- Repeat a cut matrix through every later refinement, with zero padding. -/
def tower (n : ℕ) (A : Op Space) : ℕ → Op Space :=
  Nat.rec (motive := fun _ => Op Space) A
    (fun j prev => if n ≤ j then advance r p j prev else A)

theorem base (n : ℕ) (A : Op Space) : tower r p n A n = A := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if n+1 ≤ n then advance r p n (tower r p (n+1) A n) else A) = A
    exact ite_eq_right (by omega)

theorem raise_at {n m : ℕ} (h : n ≤ m) (A : Op Space) :
    tower r p n A (m+1) = advance r p m (tower r p n A m) := ite_eq_left h

theorem tower_inside {n m : ℕ} (h : n ≤ m) {A : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) (x : Space) :
    Inside (widthAt r p m) (tower r p n A m x) := by
  induction m, h using Nat.le_induction with
  | base => rw [base];exact ha _
  | succ m h _ => rw [raise_at r p h];exact advance_inside r p m _ _

theorem tower_norm {n m : ℕ} (h : n ≤ m) (A : Op Space) :
    ‖tower r p n A m‖ ≤ ‖A‖ := by
  induction m, h using Nat.le_induction with
  | base => rw [base]
  | succ m h ih => rw [raise_at r p h];exact (advance_norm r p m _).trans ih

theorem tower_gap {n m : ℕ} (h : n+1 ≤ m) :
    ‖tower r p (n+1) (p (n+1)).a m - tower r p n (p n).a m‖ ≤ θ (r.a n).state n := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [base,raise_at r p le_rfl,base]
    exact adjacent r p n
  | succ m h ih =>
    rw [raise_at r p h,raise_at r p (Nat.le_of_succ_le h),← advance_sub]
    exact (advance_norm r p m _).trans ih

def SimpleAt (n : ℕ) (f : ℝ → ℂ) :=
  ∃ x : Space, Inside (widthAt r p n) x ∧ stepFunction r p n x = f

def Dyadic (f : ℝ → ℂ) := ∃ n, SimpleAt r p n f

theorem SimpleAt.later {n m : ℕ} {f : ℝ → ℂ}
    (hf : SimpleAt r p n f) (h : n ≤ m) : SimpleAt r p m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih =>
    obtain ⟨x,hx,e⟩ := ih
    exact ⟨_,copy_inside r p m hx,(copy_step r p m hx).trans e⟩

theorem fixed_step {n m : ℕ} (h : n ≤ m) {A : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) {f : ℝ → ℂ} (hf : SimpleAt r p m f) :
    liftFn r p (m+1) (tower r p n A (m+1)) f = liftFn r p m (tower r p n A m) f := by
  obtain ⟨x,hx,rfl⟩ := hf
  rw [liftFn,liftFn,sample_step r p m hx,raise_at r p h,← copy_step r p m hx,
    sample_step r p (m+1) (copy_inside r p m hx),
    advance_copy r p m (tower_inside r p h ha) hx,copy_step r p m (tower_inside r p h ha x)]

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


/-- This formula is used only on the union of the finite step spaces.
On that union the expression defining the limit is eventually constant. -/
def act (n : ℕ) (A : Op Space) (f : ℝ → ℂ) :=
  limUnder atTop (fun m => liftFn r p m (tower r p n A m) f)

theorem act_at {n m : ℕ} (h : n ≤ m) {A : Op Space}
    (ha : ∀ y, Inside (widthAt r p n) (A y)) {f : ℝ → ℂ} (hf : SimpleAt r p m f) :
    act r p n A f = liftFn r p m (tower r p n A m) f := by
  unfold act
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with l hl
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    exact ih.trans (fixed_step r p (h.trans hl) ha (SimpleAt.later r p hf hl)).symm

theorem act_step (n : ℕ) {A : Op Space} (ha : ∀ y, Inside (widthAt r p n) (A y))
    {x : Space} (hx : Inside (widthAt r p n) x) :
    act r p n A (stepFunction r p n x) = stepFunction r p n (A x) := by
  rw [act_at r p le_rfl ha ⟨x,hx,rfl⟩,base,liftFn,sample_step r p n hx]

theorem acts_inside (n : ℕ) (x : Space) : Inside (widthAt r p n) ((p n).a x) :=
  step_inside _ _ le_rfl x

def stageAct (n : ℕ) := act r p n (p n).a

theorem invariant (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) :
    Dyadic r p (stageAct r p n f) := by
  obtain ⟨m,hm⟩ := hf
  let l := max n m
  have h : n ≤ l := le_max_left _ _
  have hi := SimpleAt.later r p hm (le_max_right n m)
  rw [stageAct,act_at r p h (acts_inside r p n) hi]
  exact ⟨l,_,tower_inside r p h (acts_inside r p n) (sample r p l f),rfl⟩

theorem true_orbit (n k : ℕ) :
    (stageAct r p n)^[k] (initial r p 0) =
      stepFunction r p n (((p n).a ^ k) (startVec (r.a n).state.o)) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,← common_vector r p n]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',mul_apply_eq_comp]
    exact act_step r p n (acts_inside r p n) (orbit_inside r p n k)

theorem stage_matching (k : ℕ) :
    ∀ᶠ n in atTop, momentAt (r.a n).state.o k =
      ∫ t, density r p n t * ((stageAct r p n)^[k] (initial r p 0)) t := by
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [true_orbit,orbit_integral r p (hn.trans_lt (cut_large r p n))]

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


theorem sample_bound (n : ℕ) {M : ℝ} {f : ℝ → ℂ} (hf : ∀ t, ‖f t‖ ≤ M) :
    ‖sample r p n f‖ ≤ M := by
  have hM := (norm_nonneg _).trans (hf 0)
  apply (BoundedContinuousFunction.norm_le hM).mpr
  intro i
  rw [sample_at]
  split
  · have hs : volume (tile r p n i) < ⊤ := by
      rw [tile,interval,Real.volume_Ico];exact ENNReal.ofReal_lt_top
    rw [norm_mul,norm_pow,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hs
      (fun t _ => hf t)) (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
    rw [length_tile]
    field_simp
    exact le_rfl
  · rw [norm_zero];exact hM

theorem stage_gap (n : ℕ) {f : ℝ → ℂ} (hf : Dyadic r p f) {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M)
    (t : ℝ) : ‖stageAct r p (n+1) f t - stageAct r p n f t‖ ≤ θ (r.a n).state n * M := by
  obtain ⟨m,hm⟩ := hf
  let l := max (n+1) m
  have h : n+1 ≤ l := le_max_left _ _
  have hi := SimpleAt.later r p hm (le_max_right (n+1) m)
  let x := sample r p l f
  let A := tower r p (n+1) (p (n+1)).a l
  let B := tower r p n (p n).a l
  rw [stageAct,stageAct,act_at r p h (acts_inside r p (n+1)) hi,
    act_at r p (Nat.le_of_succ_le h) (acts_inside r p n) hi,liftFn,liftFn,
    ← Pi.sub_apply,← step_sub]
  exact (step_bound r p l ((A-B) x) t).trans (((A-B).le_opNorm x).trans
    (mul_le_mul (tower_gap r p h) (sample_bound r p l hb) (norm_nonneg _)
      (positive_charge n (r.a n).state.pos).le))

theorem stage_limit {f : ℝ → ℂ} (hf : Dyadic r p f) {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M) :
    ∃ g : ℝ → ℂ, (∀ t, Tendsto (fun n => stageAct r p n f t) atTop (𝓝 (g t))) ∧
      ∀ n t, ‖stageAct r p n f t - g t‖ ≤ M * (1/2:ℝ)^n / (1-1/2) := by
  have hn := (norm_nonneg _).trans (hb 0)
  have hd (t : ℝ) (n : ℕ) : dist (stageAct r p n f t) (stageAct r p (n+1) f t) ≤ M*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm,mul_comm M]
    exact (stage_gap r p n hf hb t).trans (mul_le_mul_of_nonneg_right (theta_le _ _) hn)
  have ht (t : ℝ) : ∃ y, Tendsto (fun n => stageAct r p n f t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) M (by norm_num) (hd t))
  choose g hg using ht
  refine ⟨g,hg,fun n t => ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto (1/2) M (by norm_num) (hd t) (hg t) n

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
