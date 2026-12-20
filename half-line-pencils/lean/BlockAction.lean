module
public import MatchingSpace
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace MatchSpace
open Orbit


open Shift

/-- Actual scalar weights, read as ratios of the block prefix products. -/
def gamma (l : ℕ → ℝ) (p i : ℕ) := mass l p 0 (i+1) / mass l p 0 i

variable {w : Shift.Space} {x : ℕ → ℂ} {C : ℝ} {l : ℕ → ℝ} {p : ℕ}

theorem gamma_eq (hl : ∀ i, 0 < l i) (hp : 0 < p) (i : ℕ) :
    gamma l p i = if (i+1)/p = i/p then 1 else l (i/p) := by
  have pos : 0 < product l (i/p) := Finset.prod_pos fun j _ => hl j
  simp only [gamma,mass,zero_add]
  split
  next e => rw [e,div_self pos.ne']
  next e =>
    have eq : (i+1)/p = i/p + 1 := by
      have lo := Nat.div_le_div_right (c := p) (Nat.le_succ i)
      have hi := Nat.div_le_div_right (c := p) (Nat.add_le_add_left hp i)
      rw [Nat.add_div_right _ hp] at hi
      exact le_antisymm hi (Nat.succ_le_of_lt (lt_of_le_of_ne lo (Ne.symm e)))
    rw [eq,product,Finset.prod_range_succ]
    exact mul_div_cancel_left₀ _ pos.ne'

def Action (l : ℕ → ℝ) (p : ℕ) (T : Op (Ambient w)) :=
  (∀ i, T (unit w i) = (gamma l p i : ℂ) • unit w (i+1)) ∧
  ∀ (r : Test w) (u v : Ambient w),
    (∀ q : Test w, q.len = r.len → u q = v q) → T u r = T v r

theorem build (w : Shift.Space) (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) : ∃ T : Op (Ambient w), Action l p T := by
  obtain ⟨c,hc⟩ := hd.bddAbove_range
  let M := max 1 c
  have hm : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hg (i) : 0 < gamma l p i ∧ gamma l p i ≤ M := by
    rw [gamma_eq hl hp]
    split
    · exact ⟨one_pos,le_max_left _ _⟩
    · exact ⟨hl _,(hc (Set.mem_range_self _)).trans (le_max_right _ _)⟩
  let pull := fun (r : Test w) => (⟨r.len,fun i => ((gamma l p i / M : ℝ) : ℂ) * r.f (i+1),
    by intro i hi;rw [r.cut _ (by omega),mul_zero], by
      obtain ⟨σ,hσ,he⟩ := r.allowed
      refine ⟨fun i => σ (i+1),hσ.comp Nat.succ_injective,fun i => ?_⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (hg i).1 hm)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hm).mpr (hg i).2)).trans (he _)⟩ : Test w)
  have bound (v : Ambient w) (r : Test w) : ‖(M:ℂ) * v (pull r)‖ ≤ M * ‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) hm.le
  let S : Ambient w →ₗ[ℂ] Ambient w := {
    toFun v := pack _ _ (bound v)
    map_add' := by
      intro u v
      ext r
      exact mul_add (M:ℂ) (u (pull r)) (v (pull r))
    map_smul' := by
      intro a u
      ext r
      exact mul_left_comm (M:ℂ) a (u (pull r)) }
  let T := S.mkContinuous M (fun v =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hm.le (norm_nonneg _))).mpr (bound v))
  refine ⟨T,?_,?_⟩
  · intro i
    ext r
    change (M:ℂ) * (((gamma l p i / M : ℝ) : ℂ) * r.f (i+1)) =
      (gamma l p i:ℂ) * r.f (i+1)
    rw [← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ hm.ne']
  · intro r u v h
    exact congrArg ((M:ℂ) * ·) (h (pull r) rfl)

variable {T : Op (Ambient w)}

theorem Action.power (ht : Action l p T) (hl : ∀ i, 0 < l i) (n i : ℕ) :
    (T^n) (unit w i) =
      ((mass l p i n / mass l p i 0 : ℝ) : ℂ) • unit w (i+n) := by
  induction n with
  | zero => simp [div_self (pre_pos hl p i 0).ne']
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,ht.1,smul_smul,
      ← Complex.ofReal_mul,Nat.add_assoc]
    have g : gamma l p (i+n) = mass l p i (n+1) / mass l p i n := by
      simp [gamma,mass,Nat.add_assoc]
    rw [g,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (pre_pos hl p i n).ne']

theorem Action.truncate (ht : Action l p T) (h : Bound w x C) (r : Test w) (n m : ℕ)
    (hm : r.len ≤ m) :
    (T^n) (vector h) r = (T^n) (MatchSpace.trunc w x m) r := by
  induction n generalizing r with
  | zero => exact form_eq x r hm
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact ht.2 r _ _ fun q hq => ih q (hq.le.trans hm)


theorem Action.block (ht : Action l p T) (hl : ∀ i, 0 < l i) (hp : 0 < p) (i : ℕ) :
    (T^p) (unit w i) = (l (i/p) : ℂ) • unit w (i+p) := by
  have pos : 0 < product l (i/p) := Finset.prod_pos fun j _ => hl j
  have eq : mass l p i p = mass l p i 0 * l (i/p) := by
    simp only [mass,Nat.add_zero,Nat.add_div_right i hp,product,Finset.prod_range_succ]
  rw [ht.power hl,eq,mul_div_cancel_left₀ _ (pre_pos hl p i 0).ne']

theorem Action.block_trunc (ht : Action l p T) (hl : ∀ i, 0 < l i) (hp : 0 < p)
    (x : ℕ → ℂ) (m : ℕ) :
    (T^p) (trunc w x m) = ∑ i ∈ Finset.range m,
      (x i * (l (i/p) : ℂ)) • unit w (i+p) := by
  simp only [trunc,map_sum,map_smul,ht.block hl hp,smul_smul]

theorem unit_mem (w : Shift.Space) (s i : ℕ) (hi : s ≤ i) :
    unit w i ∈ tail w s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨i-s,congrArg (unit w) (Nat.add_sub_of_le hi)⟩)

theorem Action.smooth_limit (ht : Action l p T) (hl : ∀ i, 0 < l i)
    (hd : Tendsto l atTop (𝓝 0)) (hp : 0 < p) (h : Bound w x C) :
    Tendsto (fun m => (T^p) (trunc w x m)) atTop (𝓝 ((T^p) (vector h))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc : 0 ≤ C := by simpa using h id Function.injective_id 0
  let δ := ε/(C+1)
  have hd' : 0 < δ := div_pos he (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually_lt_const hd')
  filter_upwards [eventually_ge_atTop (N*p)] with m hm
  rw [dist_comm,dist_eq_norm]
  have cost : δ*C < ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  apply lt_of_le_of_lt _ cost
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  change ‖(T^p) (vector h) r - (T^p) (trunc w x m) r‖ ≤ _
  rw [ht.truncate h r p (m+r.len) (by omega),ht.block_trunc hl hp,
    ht.block_trunc hl hp,eval_sum,eval_sum,Finset.sum_range_add,add_sub_cancel_left]
  obtain ⟨σ,hσ,hf⟩ := r.allowed
  have hi : Function.Injective (fun j => σ (j+p)) :=
    hσ.comp (fun _ _ e => Nat.add_right_cancel e)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (part (f := fun k => ‖x k‖ * ‖w (σ (k+p))‖) (fun k => by positivity)
      (h _ hi) m r.len) hd'.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have small := (hN ((m+i)/p) ((Nat.le_div_iff_mul_le hp).mpr
    (hm.trans (Nat.le_add_right m i)))).le
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hl _),
    mul_comm ‖x _‖,mul_assoc]
  exact mul_le_mul small (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))
    (by positivity) hd'.le

theorem Action.smooth (ht : Action l p T) (hl : ∀ i, 0 < l i)
    (hd : Tendsto l atTop (𝓝 0)) (hp : 0 < p) (h : Bound w x C) :
    (T^p) (vector h) ∈ tail w p := by
  apply Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto
    (ht.smooth_limit hl hd hp h)
  filter_upwards with m
  rw [ht.block_trunc hl hp]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (unit_mem w _ _ (Nat.le_add_left _ _))

end MatchSpace
end TQ
end
