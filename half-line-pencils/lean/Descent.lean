module
public import Reduction
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Descent

/-- At height zero a bad leaf violates at least one of the normalized
thresholds. The rows of loss can track the two upper bounds, the matching
cost, and the two forced-coordinate errors separately. -/
structure Split (V : ℕ → Type*) (I : Type*) (a : ℝ) (b : ℕ → ℝ) where
  left : ∀ k, V (k+1) → V k
  right : ∀ k, V (k+1) → V k
  score : ∀ k, V k → ℝ
  cost : ∀ k, V k → ℝ
  loss : ∀ k, V k → I → ℝ
  nonneg : ∀ v i, 0 ≤ loss 0 v i
  zero : ∀ v, 0 ≤ score 0 v
  margin : ∀ v, (∀ i, loss 0 v i < 1) → a ≤ score 0 v
  average : ∀ k v, (cost k (left k v) + cost k (right k v))/2 ≤ cost (k+1) v
  defects : ∀ k v i, (loss k (left k v) i + loss k (right k v) i)/2 ≤ loss (k+1) v i
  split : ∀ k v, (score k (left k v) + score k (right k v))/2 ≤
    score (k+1) v + (b k - b (k+1)) * cost (k+1) v

variable {V : ℕ → Type*} {I : Type*} [Fintype I] {a : ℝ} {b : ℕ → ℝ}

/-- The fraction of good leaves and the tree inequalities are both outputs.
The last argument allows the root cost to be rounded up. -/
theorem tree (d : Split V I a b) (hb : Antitone b) (k : ℕ) (v : V k) (J : ℝ)
    (hj : d.cost k v ≤ J) :
    ∃ p, Tree b a k (d.score k v) J p ∧ 1 ≤ p + ∑ i, d.loss k v i := by
  classical
  induction k generalizing J with
  | zero =>
    by_cases h : ∀ i, d.loss 0 v i < 1
    · exact ⟨1,.good (d.margin v h),le_add_of_nonneg_right
        (Finset.sum_nonneg (fun i _ => d.nonneg v i))⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨0,.bad (d.zero v),by
        rw [zero_add]
        exact hi.trans (Finset.single_le_sum (fun j _ => d.nonneg v j) (Finset.mem_univ i))⟩
  | succ k ih =>
    obtain ⟨p,hp,h₁⟩ := ih (d.left k v) _ le_rfl
    obtain ⟨q,hq,h₂⟩ := ih (d.right k v) _ le_rfl
    have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.defects k v i)
    rw [← Finset.sum_div,Finset.sum_add_distrib] at h₃
    have h₄ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (hb (Nat.le_succ k)))
    exact ⟨_,.step hp hq ((d.average k v).trans hj)
      ((d.split k v).trans (add_le_add le_rfl h₄)),by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : ℕ → Op E} {x : E} {φ : E →L[ℂ] ℂ}

def value (A : ℕ → Op E) (x : E) (φ : E →L[ℂ] ℂ) (p : ℂ[X]) (j : ℕ) :=
  (φ ((Polynomial.aeval (A j) p) (A j x))).re

theorem telescope (f : ℕ → ℝ) (J : ℝ) (hJ : 0 ≤ J) (floor : ∀ i, 0 ≤ b i)
    (k : ℕ) (step : ∀ i ≥ k, f i ≤ f (i+1) + (b i-b (i+1))*J) :
    ∀ j ≥ k, f k ≤ f j + b k * J := by
  intro j hj
  suffices hh : f k + b j * J ≤ f j + b k * J from
    (le_add_of_nonneg_right (mul_nonneg (floor j) hJ)).trans hh
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => linarith [step j hj]

/-- A fixed starting level n in Section 7. The controls are all local
or refer to a single root. No tree, good-leaf mass or later-cut bound is
assumed. -/
structure Estimates (V : ℕ → Type*) (I : Type*) [Fintype I]
    (A : ℕ → Op E) (x : E) (φ : E →L[ℂ] ℂ) where
  n : ℕ
  a : ℝ
  J : ℝ
  b : ℕ → ℝ
  err : ℕ → ℝ
  pos : 0 < a
  cost : 0 ≤ J
  anti : Antitone b
  floor : ∀ i, 0 ≤ b i
  budget : b 0 * J ≤ a/4
  vanishes : Tendsto b atTop (𝓝 0)
  approximation : Tendsto err atTop (𝓝 0)
  data : Split V I a b
  root : ∀ k, V k
  costRoot : ∀ k, data.cost k (root k) ≤ J
  union : ∀ k, ∑ i, data.loss k (root k) i ≤ 1/2
  witness : ∀ k, ∃ q : ℂ[X],
    data.score k (root k) ≤ value A x φ q (n+k) + err k ∧
    ∀ i ≥ k, value A x φ q (n+i) ≤ value A x φ q (n+(i+1)) + (b i-b (i+1))*J

def Estimates.test (t : Estimates V I A x φ) : CutTest A x φ where
  a := t.a
  J := t.J
  b := t.b
  err k := t.err k + t.b k * t.J
  pos := t.pos
  cost := t.cost
  anti := t.anti
  floor := t.floor
  budget := t.budget
  approx := by simpa using t.approximation.add (t.vanishes.mul_const t.J)
  nodes := by
    intro k
    obtain ⟨p,hp,h⟩ := tree t.data t.anti k (t.root k) t.J (t.costRoot k)
    obtain ⟨q,hq,hstep⟩ := t.witness k
    refine ⟨_,p,q,hp,by linarith [t.union k],?_⟩
    filter_upwards [eventually_ge_atTop (t.n+k)] with j hj
    have le := telescope (fun i => value A x φ q (t.n+i)) t.J t.cost t.floor k hstep
      (j-t.n) (by omega)
    rw [Nat.add_sub_of_le (by omega : t.n ≤ j)] at le
    change _ ≤ value A x φ q j + _
    linarith

theorem separate {T : Op E} (h : Tendsto A atTop (𝓝 T)) (t : Estimates V I A x φ) :
    ∃ q : ℂ[X], 0 < (φ ((Polynomial.aeval T q) (T x))).re := by
  obtain ⟨d⟩ := cut_test_limit h t.test
  exact d.positive

section Matching
variable {D P : Type*} [Fintype D] [Fintype P]

/-- The finite rearrangement pairing, written as a maximum over matchings. -/
def matching (v w : D → ℂ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty
    (fun σ : Equiv.Perm D => ∑ i, ‖v i‖ * ‖w (σ i)‖)

theorem best (v w : D → ℂ) :
    ∃ σ : Equiv.Perm D, matching v w = ∑ i, ‖v i‖ * ‖w (σ i)‖ := by
  classical
  obtain ⟨σ,_,e⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun σ : Equiv.Perm D => ∑ i, ‖v i‖ * ‖w (σ i)‖)
  exact ⟨σ,e⟩

theorem bound (v w : D → ℂ) (σ : Equiv.Perm D) :
    ∑ i, ‖v i‖ * ‖w (σ i)‖ ≤ matching v w := by
  classical
  exact Finset.le_sup' (s := Finset.univ) (fun π : Equiv.Perm D => ∑ i, ‖v i‖ * ‖w (π i)‖)
    (Finset.mem_univ σ)

theorem triangle (v u w : D → ℂ) :
    matching (v+u) w ≤ matching v w + matching u w := by
  obtain ⟨σ,h⟩ := best (v+u) w
  rw [h]
  refine le_trans ?_ (add_le_add (bound v w σ) (bound u w σ))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))

theorem submatch (v w : P → ℂ) (f : D → P) (hf : Function.Injective f)
    (σ : Equiv.Perm D) :
    ∑ i, ‖v (f i)‖ * ‖w (f (σ i))‖ ≤ matching v w := by
  classical
  let e := Equiv.ofInjective f hf
  let π := σ.extendDomain e
  have eq (i) : π (f i) = f (σ i) := Equiv.Perm.extendDomain_apply_image σ e i
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => ‖v i‖ * ‖w (π i)‖)
    (Finset.subset_univ (Finset.univ.image f)) (fun _ _ _ => by positivity)
  rw [Finset.sum_image hf.injOn] at h
  simp_rw [eq] at h
  exact h.trans (bound _ _ π)

/-- The two retained slots can have different optimal matchings.
Any number of unused or padded parent coordinates is allowed. -/
theorem slots (v w : P → ℂ) (f : Bool × D → P) (hf : Function.Injective f) :
    matching (fun i => v (f (true,i))) (fun i => w (f (true,i))) +
    matching (fun i => v (f (false,i))) (fun i => w (f (false,i))) ≤ matching v w := by
  choose σ h using (fun b : Bool => best (fun i => v (f (b,i))) (fun i => w (f (b,i))))
  rw [h true,h false]
  have s := submatch v w f hf (Equiv.prodCongrRight σ)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at s
  exact s

theorem scaled_slots (v w : P → ℂ) (f : Bool × D → P) (hf : Function.Injective f)
    (m : ℝ) (hm : 0 ≤ m) :
    (m * matching (fun i => v (f (true,i))) (fun i => w (f (true,i))) +
    m * matching (fun i => v (f (false,i))) (fun i => w (f (false,i))))/2 ≤
    (m/2)*matching v w := by
  linarith [mul_le_mul_of_nonneg_left (slots v w f hf) hm]
end Matching

theorem symmetric {D : Type*} [Fintype D] (v w : D → ℂ) :
    matching v w = matching w v := by
  suffices h : ∀ x y : D → ℂ, matching x y ≤ matching y x from
    le_antisymm (h _ _) (h _ _)
  intro x y
  obtain ⟨σ,hσ⟩ := best x y
  rw [hσ]
  refine le_trans ?_ (bound y x σ.symm)
  rw [← Equiv.sum_comp σ (fun j => ‖y j‖ * ‖x (σ.symm j)‖)]
  simp [mul_comm]

theorem pairing {D : Type*} [Fintype D] (v w : D → ℂ) :
    ‖∑ i, v i * w i‖ ≤ matching v w := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact bound v w (Equiv.refl D)

end Descent
end TQ
end
