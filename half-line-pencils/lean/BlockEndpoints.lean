module
public import PhysicalStep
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
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


def Inside (d : ℕ) (x : Space) := ∀ i ≥ d, x i = 0
def size₁ (d : ℕ) (x : Space) := ∑ i ∈ Finset.range d, ‖x i‖

theorem pos (d : ℕ) (x : Space) : 0 ≤ size₁ d x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

@[simp] theorem size_zero (d : ℕ) : size₁ d 0 = 0 := by simp [size₁]

theorem Inside.norm {x : Space} (hx : Inside d x) : ‖x‖ ≤ size₁ d x := by
  have e := finite_expand hx
  calc
    ‖x‖ = ‖∑ i ∈ Finset.range d, x i • atom i‖ := congrArg (fun z : Space => ‖z‖) e
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _))

theorem size_scale (d : ℕ) (z : ℂ) (x : Space) :
    size₁ d (z • x) = ‖z‖ * size₁ d x := by
  simp [size₁,Finset.mul_sum]

theorem size_add (d : ℕ) (x y : Space) :
    size₁ d (x+y) ≤ size₁ d x + size₁ d y := by
  simp only [size₁,BoundedContinuousFunction.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

theorem size_sum {ι : Type*} (s : Finset ι) (d : ℕ) (x : ι → Space) :
    size₁ d (∑ i ∈ s, x i) ≤ ∑ i ∈ s, size₁ d (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (size_add d _ _).trans (add_le_add le_rfl ih)

theorem action_size {M : ℝ} (A : Op Space)
    (hA : ∀ j < d, size₁ d (A (atom j)) ≤ M) {x : Space} (hx : Inside d x) :
    size₁ d (A x) ≤ M*size₁ d x := by
  conv_lhs => rw [finite_expand hx,map_sum]
  refine (size_sum _ _ _).trans ?_
  rw [size₁,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [map_smul,size_scale,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hA _ (Finset.mem_range.mp hi)) (norm_nonneg _)

theorem row_norm (T : Op Space) (j d : ℕ) :
    ∑ i ∈ Finset.range d, ‖T (atom i) j‖ ≤ ‖T‖ := by
  let g := fun i => T (atom i) j
  let y := ∑ i ∈ Finset.range d, phase (g i) • atom i
  have eval (k) : y k = if k < d then phase (g k) else 0 := by
    change atRow k (∑ i ∈ Finset.range d, phase (g i) • atom i) = _
    simp [map_sum,map_smul,show ∀ i, atRow k (atom i) = spike i k from fun _ => rfl,spike,mul_ite]
  have le : ‖y‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro k
    rw [eval]
    split
    · exact phase_le _
    · simp
  have he : T y j = ∑ i ∈ Finset.range d, phase (g i)*g i := by
    change atRow j (T y) = _
    unfold y
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul];rfl
  have h := (T y).norm_coe_le_norm j
  rw [he,real_sum] at h
  exact h.trans ((T.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) le))

theorem flip_atom (A : Op Space) (i j : ℕ) (hi : i < d) (hj : j < d) :
    flip d A (atom i) j = A (atom j) i := by
  rw [flip_eval,ite_eq_left hj]
  simp [show ∀ k, atom i k = spike i k from fun _ => rfl,spike,mul_ite,hi]

theorem flip_powers {t : Op Space} (h : ∀ x, Inside d (t x))
    (k i j : ℕ) (hi : i < d) (hj : j < d) :
    (flip d t ^ k) (atom i) j = (t^k) (atom j) i := by
  by_cases hk : k = 0
  · rw [hk,pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    change spike i j = spike j i
    simp [spike,eq_comm]
  rw [flip_power h (by omega : 0 < k),flip_atom _ _ _ hi hj]

theorem flip_eval_poly {t : Op Space} (h : ∀ x, Inside d (t x))
    (p : ℂ[X]) (i j : ℕ) (hi : i < d) (hj : j < d) :
    aeval (flip d t) p (atom i) j = aeval t p (atom j) i := by
  change atRow j (aeval (flip d t) p (atom i)) = atRow i (aeval t p (atom j))
  rw [aeval_eq_sum_range,aeval_eq_sum_range,sum_apply,sum_apply,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,smul_apply,map_smul,map_smul]
  exact congrArg (fun z : ℂ => p.coeff k • z) (flip_powers h k i j hi hj)

theorem poly_size {t : Op Space} (h : ∀ x, Inside d (t x))
    (p : ℂ[X]) {x : Space} (hx : Inside d x) :
    size₁ d (aeval t p x) ≤ joint d t p * size₁ d x := by
  refine action_size _ (fun j hj => ?_) hx
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (row_norm (aeval (flip d t) p) j d)
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [flip_eval_poly h p i j
    (Finset.mem_range.mp hi) hj])

theorem inside_sum {ι : Type*} (s : Finset ι) {x : ι → Space}
    (h : ∀ i ∈ s, Inside d (x i)) : Inside d (∑ i ∈ s, x i) := by
  intro k hk
  change atRow k (∑ i ∈ s, x i) = _
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

theorem inside_poly {t : Op Space} (ht : ∀ x, Inside d (t x))
    (p : ℂ[X]) {x : Space} (hx : Inside d x) :
    Inside d (aeval t p x) := by
  rw [aeval_eq_sum_range,sum_apply]
  apply inside_sum
  intro k _
  have e : Inside d ((t^k) x) := by
    cases k with
    | zero => simpa using hx
    | succ k => rw [pow_succ',mul_apply_eq_comp];exact ht _
  intro i hi
  rw [smul_apply,BoundedContinuousFunction.smul_apply,e i hi,smul_zero]

theorem step_inside (c : Cut) (hρ : 0 < ρ) (hd : c.m ≤ d) (x : Space) :
    Inside d ((c.basis hρ).step d x) := by
  have sup (j : ℕ) (hj : j < d) : Inside d ((c.basis hρ).x j) := by
    intro i hi
    change c.primal ρ (c.factor ρ) j i = 0
    rw [Cut.primal,BoundedContinuousFunction.smul_apply]
    split
    · change (c.scale ρ (c.factor ρ) j:ℂ) • c.P.A i j = 0
      rw [c.left _ (by omega) _ (by omega),smul_zero]
    · change (c.scale ρ (c.factor ρ) j:ℂ) • spike j i = 0
      rw [spike,ite_eq_right (by omega),smul_zero]
  rw [Frame.step,sum_apply]
  apply inside_sum
  intro i hi j hj
  rw [Finset.mem_range] at hi
  rw [ContinuousLinearMap.smulRight_apply,BoundedContinuousFunction.smul_apply,
    sup _ (by omega) j hj,smul_zero]

def Sup (x : Blocks) (M : ℝ) := ∀ i, ‖x i‖ ≤ M
def Sum (d : ℕ) (x : Blocks) (M : ℝ) :=
  (∀ i, Inside d (x i)) ∧ ∀ n, ∑ i ∈ Finset.range n, size₁ d (x i) ≤ M

theorem matrix_sup {M C : ℝ} (hc : 1 ≤ C) (t : Op Space) (P : Square H)
    (hP : Both (fun i j => joint d t (P i j)) C) {x : Blocks} (hx : Sup x M) :
    Sup (action (substMatrix H t P) x) (C*M) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hx 0)
  intro i
  rw [action]
  split
  next hi =>
    let k : Fin (H+1) := ⟨i,by omega⟩
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hP.1 k) hm))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact ((aeval t (P k j)).le_opNorm _).trans
      (mul_le_mul (le_max_left _ _) (hx _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _)))
  · exact (hx i).trans (le_mul_of_one_le_left hm hc)

theorem matrix_sum {M C : ℝ} (hc : 1 ≤ C) {t : Op Space} (ht : ∀ x, Inside d (t x))
    (P : Square H) (hP : Both (fun i j => joint d t (P i j)) C)
    {x : Blocks} (hx : Sum d x M) :
    Sum d (action (substMatrix H t P) x) (C*M) := by
  let y := action (substMatrix H t P) x
  have hfin : ∑ i ∈ Finset.range (H+1), size₁ d (y i) ≤
      C * ∑ i ∈ Finset.range (H+1), size₁ d (x i) := by
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    calc
      _ ≤ ∑ i : Fin (H+1), ∑ j : Fin (H+1), joint d t (P i j) * size₁ d (x j.val) := by
        apply Finset.sum_le_sum
        intro i _
        unfold y
        rw [action_at]
        exact (size_sum _ _ _).trans (Finset.sum_le_sum fun j _ => poly_size ht _ (hx.1 _))
      _ ≤ _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hP.2 j) (pos _ _)
  refine ⟨?_,?_⟩
  · intro i
    rw [action]
    split
    · exact inside_sum _ fun j _ => inside_poly ht _ (hx.1 _)
    · exact hx.1 _
  intro n
  have g := hx.2 (H+1+n)
  have e : ∑ i ∈ Finset.range n, size₁ d (y i) ≤
      ∑ i ∈ Finset.range (H+1+n), size₁ d (y i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => pos _ _)
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left g (by linarith)))
  conv_lhs => rw [Finset.sum_range_add]
  conv_rhs => rw [Finset.sum_range_add,mul_add]
  refine add_le_add hfin ?_
  have same (i : ℕ) : y (H+1+i) = x (H+1+i) := by
    unfold y
    rw [action,dite_eq_right (by omega)]
  simp_rw [same]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => pos _ _) hc

end Block
end Krylov
end TQ.Bands
end
