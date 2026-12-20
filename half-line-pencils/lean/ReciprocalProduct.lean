module
public import GradedJets
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Correction
variable {p : Two} {a d : ℕ}

def substAt (p : Two) (ε : ℂ) (d : ℕ) (z : ℂ) := fibre p z⁻¹ (ε*z^d)

/-- After reciprocal substitution, no negative powers survive. -/
def diag (p : Two) (a d N : ℕ) (ε : ℂ) : ℂ[X] :=
  ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (l*a+1),
    C ((p.coeff l).coeff k * ε^l) * X^(l*d-k)

theorem eval_term (hd : a < d) (ε z : ℂ) (l k : ℕ) (hk : k ≤ l*a) :
    (z⁻¹)^k * (ε*z^d)^l = ε^l * z^(l*d-k) := by
  by_cases hl : l = 0
  · subst l
    simp at hk
    simp [hk]
  have lt := hk.trans_lt (Nat.mul_lt_mul_of_pos_left hd (Nat.pos_of_ne_zero hl))
  by_cases hz : z = 0
  · simp [hz,zero_pow (show d ≠ 0 by omega),zero_pow hl,zero_pow (show l*d-k ≠ 0 by omega)]
  rw [mul_pow,← pow_mul,Nat.mul_comm d l,pow_sub₀ z hz lt.le,inv_pow]
  ring

theorem eval_diag (hp : graded a p) (hd : a < d) (ε : ℂ)
    {N : ℕ} (hN : p.natDegree < N) (z : ℂ) :
    (diag p a d N ε).eval z = substAt p ε d z := by
  change _ = eval₂ (evalRingHom z⁻¹) (ε*z^d) p
  rw [diag,eval_finsetSum,eval₂_eq_sum_range' _ hN]
  apply Finset.sum_congr rfl
  intro l _
  change _ = (p.coeff l).eval z⁻¹ * _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hp l)),Finset.sum_mul,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_assoc,mul_assoc,eval_term hd ε z l k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem subst_entire (hp : graded a p) (hd : a < d) (ε : ℂ) :
    Differentiable ℂ (substAt p ε d) := by
  have e := funext (eval_diag hp hd ε (Nat.lt_succ_self _))
  rw [← e]
  exact Polynomial.differentiable _

theorem subst_zero (hz : p.coeff 0 = 0) (hd : a < d) (ε : ℂ) :
    substAt p ε d 0 = 0 := by
  rw [substAt,zero_pow (show d ≠ 0 by omega),mul_zero,origin,hz,eval_zero]

theorem bump_eq (B : ℕ → ℂ[X]) (J d : ℕ) (η ρ z : ℂ) :
    Placement.bump (Placement.polys B) J η ρ d z =
    substAt (segment B J) (η*ρ^d) d z := by
  rw [substAt,segment_eval,Finset.sum_range_succ]
  simp only [Placement.bump,Placement.polys,Placement.v,mul_pow,mul_assoc]

theorem prod_jet {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) (P : ℂ[X]) (eq : ∀ᶠ z in 𝓝 (0:ℂ), g z = P.eval z) :
    coeffAt (fun z => f z * g z) n = (Jet.trunc (n+1) (coeffAt f) * P).coeff n := by
  rw [← poly_coeff]
  apply (vanish (n := n+1) (hf.fun_mul hg) ((Polynomial.differentiable _).analyticAt 0)).mpr _
    n (Nat.lt_succ_self _)
  obtain ⟨r,hr,he⟩ := trunc_germ hf (n+1)
  refine ⟨fun z => r z * g z,hr.mul hg,?_⟩
  filter_upwards [eq,he] with z hz e
  rw [eval_mul,← hz,← sub_mul,e,mul_assoc]

def cell (p : Two) (m : ℕ → ℂ) (d n : ℕ) (ε : ℂ) (l k : ℕ) :=
  if l*d ≤ n+k then (p.coeff l).coeff k * ε^l * m (n+k-l*d) else 0

theorem coeff_term (p : Two) (hd : a < d)
    (m : ℕ → ℂ) (n : ℕ) (ε : ℂ) (l k : ℕ) (hk : k ≤ l*a) :
    (Jet.trunc (n+1) m * (C ((p.coeff l).coeff k * ε^l) * X^(l*d-k))).coeff n =
      cell p m d n ε l k := by
  have hkd := hk.trans (Nat.mul_le_mul_left l hd.le)
  rw [← mul_assoc,coeff_mul_X_pow',cell]
  by_cases h : l*d ≤ n+k
  · rw [ite_eq_left (show l*d-k ≤ n by omega),ite_eq_left h,coeff_mul_C,coeff_trunc,
      ite_eq_left (by omega),mul_comm,show n-(l*d-k) = n+k-l*d by omega]
  · rw [ite_eq_right (show ¬l*d-k ≤ n by omega),ite_eq_right h]

theorem coeff_diag (p : Two) (hd : a < d) (m : ℕ → ℂ) (n : ℕ) (ε : ℂ)
    {N : ℕ} (hn : n < N) :
    (Jet.trunc (n+1) m * diag p a d N ε).coeff n =
      ∑ l ∈ Finset.range (n+1), ∑ k ∈ Finset.range (l*a+1), cell p m d n ε l k := by
  simp only [diag,Finset.mul_sum,finsetSum_coeff]
  suffices h : ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range (l*a+1), cell p m d n ε l k =
      ∑ l ∈ Finset.range (n+1), ∑ k ∈ Finset.range (l*a+1), cell p m d n ε l k by
    rw [← h]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl fun k hk =>
      coeff_term p hd m n ε l k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro l _ hl
  apply Finset.sum_eq_zero
  intro k hk
  have ht := Nat.mul_le_mul_left l (show a+1 ≤ d from hd)
  rw [Nat.mul_add,Nat.mul_one] at ht
  rw [Finset.mem_range] at hl hk
  exact ite_eq_right (by omega : ¬ l*d ≤ n+k)

/-- Taylor coefficients for the product after the reciprocal substitution.
The formula is finite for every degree. -/
theorem finite_product {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hp : graded a p) (hd : a < d) (n : ℕ) (ε : ℂ) :
    coeffAt (fun z => f z * substAt p ε d z) n =
      ∑ l ∈ Finset.range (n+1), ∑ k ∈ Finset.range (l*a+1),
        cell p (coeffAt f) d n ε l k := by
  let N := n + p.natDegree + 1
  rw [prod_jet hf ((subst_entire hp hd ε).analyticAt _) n (diag p a d N ε)
    (Eventually.of_forall fun z => (eval_diag hp hd ε (by unfold N;omega) z).symm)]
  exact coeff_diag p hd _ n ε (by unfold N;omega)

def newFun (f : ℂ → ℂ) (p : Two) (ε : ℂ) (d : ℕ) (z : ℂ) :=
  f z * Complex.exp (substAt p ε d z)

theorem new_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hd : a < d) (ε : ℂ) :
    Differentiable ℂ (newFun f p ε d) :=
  hf.mul (Complex.differentiable_exp.comp (subst_entire hp hd ε))

theorem proxy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hd : a < d) (ε : ℂ) (n : ℕ) :
    coeffAt (newFun f p ε d) n =
    coeffAt (fun z => f z * substAt (approx Complex.exp (n+1) p) ε d z) n := by
  have he := (new_entire hf hp hd ε).analyticAt 0
  have ht := (subst_entire (hp.approx Complex.exp (n+1)) hd ε).analyticAt 0
  apply (vanish (n := n+1) he ((hf.analyticAt 0).fun_mul ht)).mpr _ n (Nat.lt_succ_self _)
  obtain ⟨r,hr,eq⟩ := compose_trunc (Complex.differentiable_exp.analyticAt _)
    ((subst_entire hp hd ε).analyticAt 0) (subst_zero hz hd ε) (n+1)
  refine ⟨fun z => f z * r z,(hf.analyticAt 0).mul hr,?_⟩
  filter_upwards [eq] with z h
  rw [newFun,← mul_sub,substAt,substAt,eval_approx]
  unfold substAt at h
  rw [h]
  ring

def array (p : Two) (z : ℕ × ℕ) := (row Complex.exp p z.1).coeff z.2

theorem degree (hp : graded a p) (l k : ℕ) (h : l*a < k) : array p (l,k) = 0 :=
  coeff_eq_zero_of_natDegree_lt ((hp.row _ _).trans_lt h)

theorem exp_product {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hd : a < d) (ε : ℂ) (n : ℕ) :
    coeffAt (newFun f p ε d) n =
      ∑ l ∈ Finset.range (n+1), ∑ k ∈ Finset.range (l*a+1),
        if l*d ≤ n+k then array p (l,k) * ε^l * coeffAt f (n+k-l*d) else 0 := by
  rw [proxy hf hp hz hd,finite_product (hf.analyticAt 0) (hp.approx _ _) hd]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k _ => ?_
  rw [cell,stable (Complex.differentiable_exp.analyticAt _) hz (Finset.mem_range.mp hl)]
  rfl

theorem unpack (a d j i : ℕ) (u : ℕ × ℕ → ℂ) :
    ∑ z ∈ window a d j i, u z =
    ∑ l ∈ Finset.range (j*d+i+1+1), ∑ k ∈ Finset.range (l*a+1), u (l,k) := by
  unfold window
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    exact Finset.sum_image (fun k _ t _ e => congrArg Prod.snd e)
  · intro l _ r _ h
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp hw
    exact h (congrArg Prod.fst e.symm)

/-- The sign convention is f = -G. Thus coeffAt f 0 = -1 and
coeffAt f (k+1) = m_k for the old normalized determinant. -/
theorem scaled_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hd : a < d) (η ρ : ℝ) (j i : ℕ) :
    coeffAt (newFun f p ((η * ρ^d : ℝ) : ℂ) d) (j*d+i+1) / (↑(η * ρ^d) : ℂ)^j =
      ∑ z ∈ window a d j i, raw (array p) (coeffAt f) η ρ d j i z := by
  rw [exp_product hf hp hz hd,unpack,Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [raw,idx,show j*d+i+1+k = j*d+i+k+1 by omega]
  split
  · push_cast
    ring
  · simp

/-- The exact row discrepancy used by choose_rows. Both moments come
from the same analytic update, before division by the weight product. -/
theorem discrepancy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hd : a < d) (η ρ : ℝ) (j i : ℕ) :
    coeffAt (newFun f p ((η * ρ^d : ℝ) : ℂ) d) (j*d+i+1) / (↑(η * ρ^d) : ℂ)^j -
      ∑ k ∈ Finset.range (j*a+1), comp (array p) (coeffAt f) d j i k =
    delta (array p) (coeffAt f) η ρ a d j i := by
  rw [scaled_coeff hf hp hz hd,delta]

theorem row_zero (p : Two) : row Complex.exp p 0 = 1 := by
  simp [row,approx,coeffAt]

theorem preserve {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : graded a p) (hz : p.coeff 0 = 0) (hd : a < d)
    (ε : ℂ) {n : ℕ} (h : n+a < d) :
    coeffAt (newFun f p ε d) n = coeffAt f n := by
  rw [exp_product hf hp hz hd]
  rw [Finset.sum_eq_single 0]
  · simp [array,row_zero]
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have le := Nat.mul_le_mul_left l (show a+(n+1) ≤ d by omega)
    rw [Nat.mul_add] at le
    have lt := Nat.le_mul_of_pos_left (n+1) (Nat.pos_of_ne_zero hl)
    exact ite_eq_right (by omega : ¬ l*d ≤ n+k)
  · simp

end Bands
end TQ
end
