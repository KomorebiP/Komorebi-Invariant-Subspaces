module
public import BlockEndpoints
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
variable {C M D A η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


def cross (F : Frame) (e : ℝ) (u : ℕ → ℝ) (d : ℕ) (x : Blocks) : Blocks
  | 0 => 0
  | j+1 => ((e:ℂ)*(u j:ℂ)*F.r (d-1) (x j)) • F.x 0

theorem inside_add {x y : Space} (a : Inside d x) (b : Inside d y) : Inside d (x+y) := by
  intro i hi
  rw [BoundedContinuousFunction.add_apply,a i hi,b i hi,add_zero]

theorem Sup.add {x y : Blocks} {K : ℝ} (a : Sup x M) (b : Sup y K) : Sup (x+y) (M+K) :=
  fun i => (norm_add_le _ _).trans (add_le_add (a i) (b i))

theorem Sum.add {x y : Blocks} {K : ℝ} (a : Sum d x M) (b : Sum d y K) :
    Sum d (x+y) (M+K) := by
  refine ⟨fun i => inside_add (a.1 i) (b.1 i),fun n => ?_⟩
  exact (Finset.sum_le_sum (fun i _ => size_add d (x i) (y i))).trans
    (by rw [Finset.sum_add_distrib];exact add_le_add (a.2 n) (b.2 n))

theorem start_bound (c : Cut) (hρ : 0 < ρ) (hd : c.m ≤ d) :
    Inside d ((c.basis hρ).x 0) ∧
      size₁ d ((c.basis hρ).x 0) ≤ c.massAt 0 * c.P.cap := by
  change Inside d (c.primal ρ (c.factor ρ) 0) ∧
      size₁ d (c.primal ρ (c.factor ρ) 0) ≤ _
  rw [Cut.primal,Cut.scale,ite_eq_left c.pos,ite_eq_left c.pos]
  constructor
  · intro i hi
    change (c.massAt 0:ℂ)*c.P.A i 0 = 0
    rw [c.left 0 c.pos i (hd.trans hi),mul_zero]
  · rw [size_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (c.mass_pos 0)]
    exact mul_le_mul_of_nonneg_left (column_bound c.P d 0) (c.mass_pos 0).le

theorem cross_bound {F : Frame} (hη : 0 < η) (hρ : 0 < ρ) (hw : ∀ j, 0 < u j ∧ u j ≤ β)
    (hd : 0 < d) (hD : 0 < D) (hl : ∀ i, ‖F.r i‖ ≤ D/ρ^i)
    (j : ℕ) (x : Space) :
    ‖(amp η ρ d:ℂ)*(u j:ℂ)*F.r (d-1) x‖ ≤ (η*ρ*β*D)*‖x‖ := by
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by unfold amp; positivity),abs_of_pos (hw j).1]
  have hβ := (hw j).1.trans_le (hw j).2
  have e := (F.r (d-1)).le_opNorm x
  unfold amp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hw j).2 (by positivity))
    (e.trans (mul_le_mul_of_nonneg_right (hl _) (norm_nonneg x))) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show ρ^d = ρ^(d-1)*ρ by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp

theorem cross_both (F : Frame) (hη : 0 < η) (hρ : 0 < ρ)
    (hw : ∀ j, 0 < u j ∧ u j ≤ β) (hd : 0 < d) (hD : 0 < D)
    (hl : ∀ i, ‖F.r i‖ ≤ D/ρ^i)
    (hi : Inside d (F.x 0)) (ha : size₁ d (F.x 0) ≤ A) (hm : 0 ≤ M) (x : Blocks) :
    let K := η*ρ*β*D*A
    (Sup x M → Sup (cross F (amp η ρ d) u d x) (K*M)) ∧
    (Sum d x M → Sum d (cross F (amp η ρ d) u d x) (K*M)) := by
  intro K
  have hβ := (hw 0).1.trans_le (hw 0).2
  have hA := (pos _ _).trans ha
  have hk : 0 ≤ K := by unfold K;positivity
  let y := cross F (amp η ρ d) u d x
  have inner (i) : Inside d (y i) := by
    cases i with
    | zero => exact fun _ _ => rfl
    | succ i =>
      intro k h
      unfold y
      rw [cross,BoundedContinuousFunction.smul_apply,hi k h,smul_zero]
  have e (i) : size₁ d (y (i+1)) ≤ K * ‖x i‖ := by
    unfold y
    rw [cross,size_scale]
    exact (mul_le_mul (cross_bound hη hρ hw hd hD hl i (x i)) ha (pos _ _) (by positivity)).trans_eq
      (by unfold K;ring)
  constructor
  · rintro hx (_|i)
    · rw [cross,norm_zero];positivity
    · exact (inner _).norm.trans ((e i).trans (mul_le_mul_of_nonneg_left (hx i) hk))
  intro hx
  refine ⟨inner,?_⟩
  rintro (_|n)
  · simp;positivity
  rw [Finset.sum_range_succ']
  change (∑ i ∈ Finset.range n, size₁ d (y (i+1))) + size₁ d 0 ≤ _
  rw [size_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.2 n) hk)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (e i).trans
    (mul_le_mul_of_nonneg_left (hx.1 i).norm hk)

def copiesOf (T : Op Space) (x : Blocks) : Blocks := fun i => T (x i)

theorem commutes (t : Op Space) (p : ℂ[X]) :
    Commute (aeval t p) t := by
  have eq := (Commute.all p X).map (aeval t)
  rwa [aeval_X] at eq

theorem action_comm (P : Square H) (t : Op Space) (x : Blocks) :
    action (substMatrix H t P) (copiesOf t x) =
      copiesOf t (action (substMatrix H t P) x) := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change action (substMatrix H t P) (copiesOf t x) k.val =
      t (action (substMatrix H t P) x k.val)
    rw [action_at,action_at,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact DFunLike.congr_fun (commutes t (P k j)).eq (x j.val)
  · simp [copiesOf,action,hi]

theorem change_both (c : Cut) (hρ : 0 < ρ) (hd : c.m < d) (x : Blocks) :
    (Sup x 1 → Sup (copiesOf (c.change hρ d) x) ρ) ∧
    (Sum d x 1 → Sum d (copiesOf (c.change hρ d) x) ρ) := by
  constructor
  · intro h i
    exact ((c.change hρ d).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (h i)).trans (c.sup_change hρ hd))
  · intro h
    constructor
    · intro i j hj
      change c.change hρ d (x i) j = _
      rw [c.change_entry hρ hd,ite_eq_right (by omega),ite_eq_right (by omega)]
    intro n
    calc
      _ ≤ ∑ i ∈ Finset.range n, ρ * size₁ d (x i) :=
        Finset.sum_le_sum fun i _ => action_size _ (fun j _ => c.col_change hρ hd d j) (h.1 i)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right hρ.le (h.2 n)

theorem split_step (F : Frame) (d : ℕ) (e : ℝ) (u : ℕ → ℝ) (x : Blocks) :
    coupled F e u d x = copiesOf (F.step d) x + cross F e u d x := by
  funext i
  cases i with
  | zero => exact (add_zero _).symm
  | succ i => rfl

variable {o : Old Ω} {J start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}

theorem decomposition (P : Physical o L H σ J w β ε C ξ c ρ hρ η d start) (x : Blocks) :
    let F := c.basis hρ
    P.S x - copiesOf (F.step c.m) x =
      copiesOf (c.change hρ d) x + P.change (cross F (amp η ρ d) P.data.data.u d (P.change.symm x)) := by
  intro F
  have e (v) : P.change (copiesOf (F.step d) v) = copiesOf (F.step d) (P.change v) :=
    action_comm (V H σ) _ _
  change P.change (coupled F (amp η ρ d) P.data.data.u d (P.change.symm x)) - _ = _
  rw [split_step,map_add,e,P.change.apply_symm_apply]
  have id : copiesOf (c.change hρ d) x = copiesOf (F.step d) x - copiesOf (F.step c.m) x := rfl
  rw [id]
  abel

def First (P : Physical o L H σ J w β ε C ξ c ρ hρ η d start) :=
  ∃ b : ℝ, b < ξ ∧ ∀ x : Blocks,
    let y := P.S x - copiesOf ((c.basis hρ).step c.m) x
    (Sup x 1 → Sup y b) ∧ (Sum d x 1 → Sum d y b)

theorem first_estimate (P : Physical o L H σ J w β ε C ξ c ρ hρ η d start)
    (hC : 1 ≤ C) (hη : 0 < η) (hw : ∀ i, w i ≤ β)
    (hD : 0 < D) (hl : ∀ i, ‖(c.basis hρ).r i‖ ≤ D/ρ^i)
    (small : ρ + C * (η*ρ*β*D*(c.massAt 0*c.P.cap) * (C*1)) < ξ) : First P := by
  let F := c.basis hρ
  let t := F.step d
  have hd := P.data.larger
  have h := step_inside c hρ hd.le
  have h1 := start_bound c hρ hd.le
  have hu (j) : 0 < P.data.data.u j ∧ P.data.data.u j ≤ β :=
    ⟨(P.data.data.pos j).1,(P.data.data.pos j).2.trans (hw j)⟩
  refine ⟨_,small,?_⟩
  intro x
  dsimp only
  rw [decomposition]
  have hc := change_both c hρ hd x
  have hv := cross_both F hη hρ hu (c.pos.trans hd) hD hl h1.1 h1.2
    (show 0 ≤ C*1 by linarith) (P.change.symm x)
  constructor
  · intro hx
    have hb : Sup (P.change.symm x) (C*1) :=
      matrix_sup hC t (back H σ d) P.reverse hx
    exact (hc.1 hx).add (matrix_sup hC t (V H σ) P.front (hv.1 hb))
  · intro hx
    have hb : Sum d (P.change.symm x) (C*1) :=
      matrix_sum hC h (back H σ d) P.reverse hx
    exact (hc.2 hx).add (matrix_sum hC h (V H σ) P.front (hv.2 hb))

/-- The ceiling may depend on the fixed cut and ρ, but precedes d.
This is the quantifier order needed by the interpolation. -/
theorem choose_bridge (o : Old Ω) (hC : 1 ≤ C) (hβ : 0 < β)
    (hξ : 0 < ξ) (hw : ∀ i, w i ≤ β) (c : Cut) (hρ : 0 < ρ) (hr : ρ < ξ/4)
    (L H J : ℕ) (σ : ℕ → ℂ) (ε : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ η : ℝ, 0 < η → η < b →
      ∀ d start, ∀ P : Physical o L H σ J w β ε C ξ c ρ hρ η d start, First P := by
  obtain ⟨T,hT,hl⟩ := c.uniform_bound hρ (c.factor_pos hρ)
  let a := C * (ρ*β*T*(c.massAt 0*c.P.cap) * (C*1))
  have ha : 0 < a := by
    have h := c.mass_pos 0
    have h1 := c.P.pos
    have h2 := one_pos.trans_le hC
    unfold a
    positivity
  refine ⟨ξ/2/a,by positivity,?_⟩
  intro η hη hb n i P
  refine first_estimate P hC hη hw hT hl ?_
  have he := (lt_div_iff₀ ha).mp hb
  unfold a at he
  linarith

end Block
end Krylov
end TQ.Bands
end
