module
public import BlockRatio
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


/-- A finite row of contractive multiples of distinct entries of w.
It can be tested against any sequence, even outside the completion. -/
structure Test (w : Shift.Space) where
  len : ℕ
  f : ℕ → ℂ
  cut : ∀ i ≥ len, f i = 0
  allowed : ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ i, ‖f i‖ ≤ ‖w (σ i)‖

instance {w} : TopologicalSpace (Test w) := ⊥
instance {w} : DiscreteTopology (Test w) := ⟨rfl⟩

abbrev Ambient (w : Shift.Space) := BoundedContinuousFunction (Test w) ℂ
variable {w : Shift.Space} {x : ℕ → ℂ} {C : ℝ}

/-- A finite upper bound on all matching sums. -/
def Bound (w : Shift.Space) (x : ℕ → ℂ) (C : ℝ) :=
  ∀ σ : ℕ → ℕ, Function.Injective σ → ∀ m,
    ∑ i ∈ Finset.range m, ‖x i‖ * ‖w (σ i)‖ ≤ C

def pack {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] (f : ι → ℂ)
    (M : ℝ) (h : ∀ i, ‖f i‖ ≤ M) : BoundedContinuousFunction ι ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨f,continuous_of_discreteTopology⟩ (M+M)
    (fun i j => by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add (h i) (h j)))

def unit (w : Shift.Space) (i : ℕ) : Ambient w :=
  pack (fun r => r.f i) ‖w‖ (by
    intro r
    obtain ⟨σ,_,h⟩ := r.allowed
    exact (h i).trans (w.norm_coe_le_norm _))

def tail (w : Shift.Space) (s : ℕ) : Submodule ℂ (Ambient w) :=
  (Submodule.span ℂ (Set.range fun j => unit w (s+j))).topologicalClosure

def trunc (w : Shift.Space) (x : ℕ → ℂ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, x i • unit w i

theorem eval_sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (i : ι → ℕ) (r : Test w) :
    (∑ j ∈ s, a j • unit w (i j)) r = ∑ j ∈ s, a j * r.f (i j) := by
  rw [BoundedContinuousFunction.sum_apply]
  rfl

def form (x : ℕ → ℂ) (r : Test w) := ∑ i ∈ Finset.range r.len, x i * r.f i

theorem Bound.le (h : Bound w x C) (r : Test w) (m : ℕ) :
    ∑ i ∈ Finset.range m, ‖x i‖ * ‖r.f i‖ ≤ C := by
  obtain ⟨σ,hσ,e⟩ := r.allowed
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i)
    (norm_nonneg _))).trans (h σ hσ m)

theorem Bound.norm (h : Bound w x C) (r : Test w) : ‖form x r‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul]
  exact h.le r _

def vector (h : Bound w x C) : Ambient w := pack (form x) C (h.norm)

theorem vector_apply (h : Bound w x C) (r : Test w) : vector h r = form x r := rfl

theorem trunc_apply (w : Shift.Space) (x : ℕ → ℂ) (m : ℕ) (r : Test w) :
    trunc w x m r = ∑ i ∈ Finset.range m, x i * r.f i :=
  eval_sum _ _ id _

theorem form_eq (x : ℕ → ℂ) (r : Test w) {m} (h : r.len ≤ m) :
    form x r = trunc w x m r := by
  rw [trunc_apply]
  exact Finset.sum_subset (Finset.range_mono h) (fun i _ hi => by
    rw [r.cut _ (le_of_not_gt (by simpa using hi)),mul_zero])

theorem Bound.coord (h : Bound w x C) (hw : w ≠ 0) :
    ∃ V : ℝ, ∀ i, ‖x i‖ ≤ V := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hh
    exact hw (by ext i;exact hh i)
  refine ⟨C / ‖w j‖, fun i => (le_div_iff₀ (norm_pos_iff.mpr hj)).mpr ?_⟩
  have t := (Finset.single_le_sum (f := fun k => ‖x k‖ * ‖w (Equiv.swap i j k)‖)
    (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
      (h _ (Equiv.swap i j).injective _)
  simpa using t

/-- Unimodular changes and any right shift of the tail use the same bound. -/
theorem Bound.phases (h : Bound w x C) (s n m : ℕ) (a : ℕ → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ k ∈ Finset.range m, (a k * x (s+k)) • unit w (s+n+k)‖ ≤ C := by
  have hc : 0 ≤ C := by simpa using h id Function.injective_id 0
  apply (BoundedContinuousFunction.norm_le hc).mpr
  intro r
  rw [eval_sum]
  obtain ⟨σ,hσ,hf⟩ := r.allowed
  apply (norm_sum_le _ _).trans
  have hi : Function.Injective (fun j => σ (n+j)) :=
    hσ.comp (fun _ _ e => Nat.add_left_cancel e)
  refine le_trans ?_ (part (f := fun k => ‖x k‖ * ‖w (σ (n+k))‖)
    (fun k => by positivity) (h _ hi) s m)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,show n+(s+i) = s+n+i by omega]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (ha _)) (hf _)
    (norm_nonneg _) (norm_nonneg _)


def phase (z : ℂ) := (‖z‖ : ℂ) / z

theorem phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem phase_mul (z : ℂ) : phase z * z = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem real_sum (m : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range m, phase (f i) * f i‖ = ∑ i ∈ Finset.range m, ‖f i‖ := by
  simp_rw [phase_mul]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

theorem bound_of {v : Ambient w} {M : ℝ} (eqv : ∀ r, v r = form x r) (hm : ‖v‖ ≤ M) :
    Bound w x M := by
  intro σ hi m
  let z := fun i => x i * w (σ i)
  let r : Test w := {
    len := m
    f i := if i < m then phase (z i) * w (σ i) else 0
    cut := fun i hi => ite_eq_right (not_lt.mpr hi)
    allowed := by
      refine ⟨σ,hi,fun i => ?_⟩
      split
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (phase_le _)
      · simp }
  have eq : v r = ∑ i ∈ Finset.range m, phase (z i) * z i := by
    rw [eqv,form]
    apply Finset.sum_congr (show Finset.range r.len = Finset.range m from rfl)
    intro i hi'
    change x i * (if i < m then phase (z i) * w (σ i) else 0) = _
    rw [ite_eq_left (Finset.mem_range.mp hi')]
    exact mul_left_comm _ _ _
  have bd := ((v).norm_coe_le_norm r).trans hm
  rw [eq,real_sum] at bd
  simpa only [z,norm_mul] using bd

/-- Thus the norm in the ambient space is exactly the supremum of
finite matching sums. -/
theorem bound_iff (h : Bound w x C) (M : ℝ) :
    Bound w x M ↔ ‖vector h‖ ≤ M := by
  constructor
  · intro e
    have hm : 0 ≤ M := by simpa using e _ Function.injective_id 0
    exact (BoundedContinuousFunction.norm_le hm).mpr e.norm
  exact bound_of (vector_apply h)

theorem Bound.dual (h : Bound w x C) (s n m : ℕ) (φ : Ambient w →L[ℂ] ℂ) :
    ∑ i ∈ Finset.range m, ‖x (s+i)‖ * ‖φ (unit w (s+(n+i)))‖ ≤ ‖φ‖ * C := by
  let z := fun i => x (s+i) * φ (unit w (s+n+i))
  let a := fun i => phase (z i)
  have e : φ (∑ k ∈ Finset.range m, (a k * x (s+k)) • unit w (s+n+k)) =
      ∑ i ∈ Finset.range m, phase (z i) * z i := by
    simp only [map_sum,map_smul,smul_eq_mul,a,z,mul_assoc]
  have le := (φ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.phases s n m a (fun _ => phase_le _)) (norm_nonneg _))
  rw [e,real_sum] at le
  simpa only [z,norm_mul,Nat.add_assoc] using le

def Test.clip (r : Test w) (m : ℕ) : Test w where
  len := m
  f i := if i < m then r.f i else 0
  cut i h := ite_eq_right (not_lt.mpr h)
  allowed := by
    obtain ⟨σ,hσ,e⟩ := r.allowed
    exact ⟨σ,hσ,fun i => by split;exact e _;simp⟩

theorem clip_fixed (w : Shift.Space) (s : ℕ) (u : Ambient w)
    (hu : u ∈ Submodule.span ℂ (Set.range fun j => unit w (s+j))) :
    ∀ᶠ m in atTop, ∀ r : Test w, u (r.clip m) = u r := by
  induction hu using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    filter_upwards [eventually_gt_atTop (s+i)] with m hm r
    exact ite_eq_left hm
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with m h1 h2 r
    exact congrArg₂ (· + ·) (h1 r) (h2 r)
  | smul c x _ hx =>
    filter_upwards [hx] with m h1 r
    exact congrArg (c * ·) (h1 r)

theorem trunc_limit (h : Bound w x C) (s : ℕ) (hv : vector h ∈ tail w s) :
    Tendsto (trunc w x) atTop (𝓝 (vector h)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp
    (show vector h ∈ closure ((Submodule.span ℂ (Set.range fun j => unit w (s+j))) :
      Set (Ambient w)) from hv) (ε/3) (by positivity)
  rw [dist_eq_norm] at hd
  filter_upwards [clip_fixed w s u hu] with m hm
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show 2*(ε/3) < ε by linarith)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  have small (t : Test w) : ‖vector h t - u t‖ ≤ ε/3 :=
    ((vector h-u).norm_coe_le_norm t).trans hd.le
  have eq : trunc w x m r = vector h (r.clip m) := by
    rw [trunc_apply,vector_apply,form]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Test.clip,Finset.mem_range.mp hi]
  change ‖trunc w x m r - vector h r‖ ≤ _
  rw [eq,two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (u r) _).trans
  rw [norm_sub_rev (u r)]
  exact add_le_add (by rw [← hm r];exact small _) (small _)


/-- The sequence representation of the completion. Single-coordinate
tests recover the entries even if w has only one nonzero coordinate. -/
theorem representation (hw : w ≠ 0) (v : Ambient w) (hv : v ∈ tail w 0) :
    ∃ (x : ℕ → ℂ) (h : Bound w x ‖v‖), vector h = v := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hh
    exact hw (by ext i;exact hh i)
  let atI (i : ℕ) : Test w := {
    len := i+1
    f k := if k = i then w j else 0
    cut k h := ite_eq_right (by omega)
    allowed := by
      refine ⟨Equiv.swap i j,(Equiv.swap i j).injective,fun k => ?_⟩
      split
      · subst k; simp
      · simp }
  let seq := fun (z : Ambient w) (i : ℕ) => z (atI i) / w j
  have eq (r : Test w) : v r = form (seq v) r := by
    have cl : IsClosed {z : Ambient w | z r = form (seq z) r} := by
      apply isClosed_eq
      · fun_prop
      · unfold form seq
        fun_prop
    apply closure_minimal _ cl (show v ∈ closure
      ((Submodule.span ℂ (Set.range fun k => unit w (0+k))) : Set (Ambient w)) from hv)
    intro z hz
    change z r = form (seq z) r
    induction hz using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      simp only [zero_add]
      have delta (k : ℕ) : seq (unit w i) k = if k = i then 1 else 0 := by
        change (if i = k then w j else 0) / w j = _
        by_cases he : i = k
        · simp [he,hj]
        · simp [he,Ne.symm he]
      simp only [form,delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_range]
      change r.f i = _
      split
      · rfl
      · exact r.cut i (by omega)
    | zero => simp [seq,form]
    | add x y _ _ hx hy =>
      rw [BoundedContinuousFunction.add_apply,hx,hy]
      simp [form,seq,add_div,add_mul,Finset.sum_add_distrib]
    | smul c x _ hx =>
      rw [BoundedContinuousFunction.smul_apply,hx]
      simp [form,seq,mul_div_assoc,mul_assoc,Finset.mul_sum]
  exact ⟨seq v,bound_of eq le_rfl,by ext r; exact (eq r).symm⟩

end MatchSpace
end TQ
end
