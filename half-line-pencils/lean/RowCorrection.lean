module
public import NormalizedTests
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 220000
namespace Correction

/-- Index zero of m is the extra moment at -1. The natural subtraction
is used only when the moment index is valid. -/
def idx (d j i l k : ℕ) := j*d+i+k+1-l*d
def active (d j i l k : ℕ) := l*d ≤ j*d+i+k+1 ∧ (l ≠ j ∨ d ≤ i+k)

instance (d j i l k) : Decidable (active d j i l k) := by
  unfold active; infer_instance

def coefficient (P : ℕ × ℕ → ℂ) (β ρ : ℝ) (z : ℕ × ℕ) := ‖P z‖ * ρ^z.2 / β^z.1
def moment (m : ℕ → ℂ) (ρ : ℝ) (i : ℕ) := ρ * ‖m i‖ / ρ^i

def term (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (η ρ : ℝ)
    (d j i : ℕ) (z : ℕ × ℕ) : ℂ :=
  if active d j i z.1 z.2 then
    P z * (((η * ρ^d)^z.1 / (η * ρ^d)^j : ℝ) : ℂ) * m (idx d j i z.1 z.2)
  else 0

def strip (u : ℕ → ℝ) (d j l k i : ℕ) :=
  if active d j i l k then u (idx d j i l k) else 0

variable {P : ℕ × ℕ → ℂ} {m : ℕ → ℂ} {η ρ β q A B : ℝ} {d : ℕ}

theorem balance (hη : 0 < η) (hρ : 0 < ρ) (hβ : 0 < β)
    (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (d j i l k : ℕ) :
    ‖term P m η ρ d j i (l,k)‖ / (β^j * ρ^i) =
    coefficient P β ρ (l,k) * (((η*β)^l / (η*β)^j) * strip (moment m ρ) d j l k i) := by
  by_cases h : active d j i l k
  · have e : ρ ^ idx d j i l k = ρ^(j*d+i+k+1) / ρ^(l*d) := by
      rw [eq_div_iff (by positivity),← pow_add,idx,Nat.sub_add_cancel h.1]
    simp only [term,strip,h,↓reduceIte,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (η*ρ^d)^l / (η*ρ^d)^j),coefficient,moment,e]
    simp only [pow_add,pow_one,Nat.mul_comm j d,Nat.mul_comm l d,pow_mul,mul_pow]
    field_simp
  · simp [term,strip,h]

theorem inject (d j l k : ℕ) :
    Set.InjOn (fun i => idx d j i l k) {i | active d j i l k} := by
  intro i hi t ht e
  have ha := (show active d j i l k from hi).1
  have hb := (show active d j t l k from ht).1
  dsimp only [idx] at e
  omega

variable {u : ℕ → ℝ}

theorem high_strip (hu : ∀ n, 0 ≤ u n)
    (bound : ∀ F : Finset ℕ, ∑ i ∈ F, (2:ℝ)^i * u i ≤ B)
    (d j l k a : ℕ) (low : ∀ i, active d j i l k → a ≤ idx d j i l k) :
    ∑ i ∈ Finset.range d, strip u d j l k i ≤ (1/2:ℝ)^a * B := by
  let F := (Finset.range d).filter (active d j · l k)
  let f := fun i => idx d j i l k
  have hi : Set.InjOn f F := (inject d j l k).mono
    (fun i h => (Finset.mem_filter.mp h).2)
  simp only [strip,← Finset.sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bound (F.image f)) (by positivity))
  rw [Finset.sum_image hi,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hh
  have ht : a ≤ f i := low i (Finset.mem_filter.mp hh).2
  change u (f i) ≤ _
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (hu _) ?_
  have h : (2:ℝ)^a ≤ 2^(f i) := pow_le_pow_right₀ (by norm_num) ht
  rw [one_div,inv_pow,inv_mul_eq_div,one_le_div (by positivity)]
  exact h

/-- Charge only the tail on the diagonal. For l < j the retained
moment index is at least (j-l)d. -/
def charge (q : ℝ) (d j l : ℕ) : ℝ :=
  if j = l then (1/2)^d else if j < l then q^(l-j) else ((1/2)^d/q)^(j-l)

theorem strip_bound (hu : ∀ n, 0 ≤ u n) (hq : 0 < q)
    (bound : ∀ F : Finset ℕ, ∑ i ∈ F, (2:ℝ)^i * u i ≤ B)
    (d j l k : ℕ) :
    q^l / q^j * (∑ i ∈ Finset.range d, strip u d j l k i) ≤ charge q d j l * B := by
  unfold charge
  split
  next h =>
    subst j
    rw [div_self (by positivity),one_mul]
    apply high_strip hu bound
    intro i hi
    have hk := hi.2.resolve_left (not_not.mpr rfl)
    unfold idx
    omega
  next hj =>
    split
    next h =>
      rw [div_eq_mul_inv,← pow_sub₀ _ hq.ne' h.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using high_strip hu bound d j l k 0 (fun _ _ => Nat.zero_le _)
    next h =>
      have le : l ≤ j := Nat.le_of_not_gt h
      have low (i) (_hi : active d j i l k) : (j-l)*d ≤ idx d j i l k := by
        rw [Nat.sub_mul]
        unfold idx
        omega
      apply (mul_le_mul_of_nonneg_left (high_strip hu bound _ _ _ _ _ low)
        (by positivity : 0 ≤ q^l / q^j)).trans
      apply le_of_eq
      rw [Nat.mul_comm (j-l),pow_mul,div_pow _ _ (j-l),← mul_assoc]
      have e : q^j = q^l * q^(j-l) := by rw [← pow_add,Nat.add_sub_of_le le]
      rw [e]
      field_simp

theorem series {f : ℕ → ℕ} {F : Finset ℕ} (hq : 0 < q) (h1 : q < 1)
    (hi : Set.InjOn f F) (hp : ∀ j ∈ F, 0 < f j) :
    ∑ j ∈ F, q^(f j) ≤ q/(1-q) := by
  let g := fun i => f i - 1
  have hg : Set.InjOn g F := by
    intro i hx j hy eq
    apply hi hx hy
    unfold g at eq
    have := hp i hx
    have := hp j hy
    omega
  have h := summable_geometric_of_lt_one hq.le h1
  have e : ∑ j ∈ F, q^(f j) = q * ∑ i ∈ F.image g, q^i := by
    rw [Finset.sum_image hg,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => by
      rw [← pow_succ',show g j+1=f j from Nat.sub_add_cancel (hp j hj)])
  rw [e]
  refine (mul_le_mul_of_nonneg_left
    (h.sum_le_tsum _ (fun _ _ => by positivity)) hq.le).trans ?_
  rw [tsum_geometric_of_lt_one hq.le h1,div_eq_mul_inv]

def price (q : ℝ) (d : ℕ) : ℝ :=
  (1/2)^d + q/(1-q) + ((1/2)^d/q)/(1-(1/2)^d/q)

theorem charges (hq : 0 < q) (h1 : q < 1) (hd : (1/2:ℝ)^d < q)
    (J l : ℕ) : ∑ j ∈ Finset.range J, charge q d j l ≤ price q d := by
  let S := Finset.range J
  let lo := S.filter (· < l)
  let hi := S.filter (l < ·)
  have L : ∑ j ∈ lo, q^(l-j) ≤ q/(1-q) := by
    apply series hq h1
    · intro i hx j hy eq
      have a : i < l := (Finset.mem_filter.mp hx).2
      have b : j < l := (Finset.mem_filter.mp hy).2
      omega
    · intro i hi
      exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  let r := (1/2:ℝ)^d/q
  have R : ∑ j ∈ hi, r^(j-l) ≤ r/(1-r) := by
    apply series (by positivity) ((div_lt_one hq).mpr hd)
    · intro i hx j hy eq
      dsimp only at eq
      have a : l < i := (Finset.mem_filter.mp hx).2
      have b : l < j := (Finset.mem_filter.mp hy).2
      omega
    · intro i hi
      exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  have eq : (∑ j ∈ S, charge q d j l) =
      (∑ j ∈ S, if j = l then (1/2:ℝ)^d else 0) +
      (∑ j ∈ lo, q^(l-j)) + ∑ j ∈ hi, r^(j-l) := by
    unfold lo hi
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j l with h|h|h
    · simp [charge,h,h.ne,not_lt.mpr h.le]
    · simp [charge,h]
    · simp [charge,h,h.ne',not_lt.mpr h.le,r]
  change (∑ j ∈ S, charge q d j l) ≤ _
  rw [eq,Finset.sum_ite_eq']
  apply add_le_add (add_le_add _ L) R
  split
  · exact le_rfl
  · positivity

theorem estimate_coefficient (hη : 0 < η) (hρ : 0 < ρ) (hβ : 0 < β)
    (hq : η*β < 1) (hd : (1/2:ℝ)^d < η*β) (hB : 0 ≤ B)
    (bound : ∀ F : Finset ℕ, ∑ i ∈ F, (2:ℝ)^i * moment m ρ i ≤ B)
    (P : ℕ × ℕ → ℂ) (J : ℕ) (z : ℕ × ℕ) :
    (∑ j ∈ Finset.range J, ∑ i ∈ Finset.range d,
      ‖term P m η ρ d j i z‖ / (β^j * ρ^i)) ≤
        coefficient P β ρ z * (price (η*β) d * B) := by
  obtain ⟨l,k⟩ := z
  have hx : 0 ≤ coefficient P β ρ (l,k) := by unfold coefficient; positivity
  have hu (i) : 0 ≤ moment m ρ i := by unfold moment; positivity
  simp_rw [balance hη hρ hβ]
  simp only [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (charges (mul_pos hη hβ) hq hd J l) hB)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => strip_bound hu (mul_pos hη hβ) bound d j l k

def err (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (η ρ : ℝ) (d : ℕ)
    (F : ℕ → ℕ → Finset (ℕ × ℕ)) (j i : ℕ) :=
  ∑ z ∈ F j i, term P m η ρ d j i z

def cost (Δ : ℕ → ℕ → ℂ) (β ρ : ℝ) (d j : ℕ) :=
  ∑ i ∈ Finset.range d, ‖Δ j i‖ / (β^j * ρ^i)

/-- The truncation sets may depend on both coordinates. In particular,
there is no global finite-support requirement on the coefficient array. -/
theorem estimate (hη : 0 < η) (hρ : 0 < ρ) (hβ : 0 < β)
    (hq : η*β < 1) (hd : (1/2:ℝ)^d < η*β) (hB : 0 ≤ B)
    (mom : ∀ F : Finset ℕ, ∑ i ∈ F, (2:ℝ)^i * moment m ρ i ≤ B)
    (coef : ∀ F : Finset (ℕ × ℕ), ∑ z ∈ F, coefficient P β ρ z ≤ A)
    (F : ℕ → ℕ → Finset (ℕ × ℕ)) :
    Summable (cost (err P m η ρ d F) β ρ d) ∧
    (∑' j, cost (err P m η ρ d F) β ρ d j) ≤ A * (price (η*β) d * B) := by
  classical
  have pp : 0 ≤ price (η*β) d := by
    have h1 := sub_pos.mpr hq
    have h2 := sub_pos.mpr ((div_lt_one (mul_pos hη hβ)).mpr hd)
    unfold price
    positivity
  have partials (J) : ∑ j ∈ Finset.range J, cost (err P m η ρ d F) β ρ d j ≤
      A * (price (η*β) d * B) := by
    let R := (Finset.range J).biUnion fun j => (Finset.range d).biUnion (F j)
    have per (j) (hj : j ∈ Finset.range J) (i) (hi : i ∈ Finset.range d) :
        ‖err P m η ρ d F j i‖ / (β^j * ρ^i) ≤
          ∑ z ∈ R, ‖term P m η ρ d j i z‖ / (β^j * ρ^i) := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨i,hi,hz⟩⟩)
        (fun _ _ _ => norm_nonneg _)
    apply le_trans (Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (per j hj)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (coef R) (mul_nonneg pp hB))
    rw [Finset.sum_mul]
    have swap (j) :
        (∑ i ∈ Finset.range d, ∑ z ∈ R, ‖term P m η ρ d j i z‖ / (β^j * ρ^i)) =
        ∑ z ∈ R, ∑ i ∈ Finset.range d, ‖term P m η ρ d j i z‖ / (β^j * ρ^i) :=
      Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun z _ => estimate_coefficient hη hρ hβ hq hd hB mom P J z
  have sm := summable_of_sum_range_le (fun j => by unfold cost;positivity) partials
  exact ⟨sm,le_of_tendsto sm.hasSum.tendsto_sum_nat (Eventually.of_forall partials)⟩

theorem moment_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Finset ℕ,
      ∑ i ∈ F, (2:ℝ)^i * moment (Jet.coeffAt f) ρ i ≤ B := by
  let z : ℂ := ((2/ρ:ℝ):ℂ)
  have hz : ‖z‖ = 2/ρ := by
    rw [show z = ((2/ρ:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h : HasSum (fun k => z^k * Jet.coeffAt f k) (f z) := by
    refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun ?_
    intro i
    dsimp only [Jet.coeffAt]
    rw [smul_eq_mul,smul_eq_mul,sub_zero]
    ring
  have sm : Summable (fun i => (2:ℝ)^i * moment (Jet.coeffAt f) ρ i) := by
    refine (h.summable.norm.mul_left ρ).congr ?_
    intro i
    rw [norm_mul,norm_pow,hz,div_pow,moment]
    ring
  exact ⟨_,tsum_nonneg (fun i => by unfold moment; positivity),
    fun F => sm.sum_le_tsum F (fun i _ => by unfold moment; positivity)⟩

theorem majorant : Summable (fun z : ℕ × ℕ => (1/2:ℝ)^z.1 * (1/2:ℝ)^z.2) := by
  have sm := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact sm.mul_of_nonneg sm (fun i => by positivity) (fun i => by positivity)

def major (C : ℝ) := ∑' z : ℕ × ℕ, C * ((1/2:ℝ)^z.1 * (1/2:ℝ)^z.2)

theorem coeff_bound {C R : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hρ : 0 < ρ) (hr : ρ ≤ R/2)
    (h : ∀ l k, ‖P (l,k)‖ ≤ C*(β/2)^l/R^k) (F : Finset (ℕ × ℕ)) :
    ∑ z ∈ F, coefficient P β ρ z ≤ major C := by
  have hp : 0 < R := by linarith
  apply le_trans _ ((majorant.mul_left C).sum_le_tsum F (fun _ _ => by positivity))
  apply Finset.sum_le_sum
  rintro ⟨l,k⟩ _
  change ‖P (l,k)‖ * ρ^k / β^l ≤ C * ((1/2)^l * (1/2)^k)
  calc
    _ ≤ C * (β/2)^l/R^k * (R/2)^k / β^l := by gcongr;exact h l k
    _ = _ := by rw [div_pow,div_pow,div_pow,div_pow,one_pow,one_pow];field_simp

theorem price_limit (q : ℝ) :
    Tendsto (price q) atTop (𝓝 (q/(1-q))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have t := h.div_const q
  have last := t.div (tendsto_const_nhds.sub t) (show (1:ℝ)-0/q ≠ 0 by simp)
  unfold price
  simpa only [zero_add,zero_div,sub_zero,add_zero,Pi.div_apply] using
    ((h.add_const (q/(1-q))).add last)

/-- First fix the small parameter. Only then impose a lower bound on d.
The choice works simultaneously for all finite coefficient windows. -/
theorem choose {C R κ η₀ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hC : 0 ≤ C) (hβ : 0 < β) (hρ : 0 < ρ) (hr : ρ ≤ R/2) (hk : 0 < κ) (h0 : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
      ∀ᶠ d in atTop, ∀ P : ℕ × ℕ → ℂ, (∀ l k, ‖P (l,k)‖ ≤ C*(β/2)^l/R^k) →
        ∀ F : ℕ → ℕ → Finset (ℕ × ℕ),
          Summable (cost (err P (Jet.coeffAt f) η ρ d F) β ρ d) ∧
          (∑' j, cost (err P (Jet.coeffAt f) η ρ d F) β ρ d j) < κ := by
  obtain ⟨B,hB,mom⟩ := moment_bound hf hρ
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have t := h.mul_const β
  have cv : Tendsto (fun i : ℕ => major C * (((1/2)^i*β)/(1-(1/2)^i*β) * B))
      atTop (𝓝 0) := by
    simpa using ((t.div (tendsto_const_nhds.sub t)
      (show (1:ℝ)-0*β ≠ 0 by simp)).mul_const B).const_mul (major C)
  obtain ⟨i,hi,hq,he⟩ := ((h.eventually_lt_const h0).and
    ((t.eventually_lt_const (show (0:ℝ)*β < 1 by simp)).and (cv.eventually_lt_const hk))).exists
  have hp : 0 < (1/2:ℝ)^i * β := by positivity
  refine ⟨_,by positivity,hi,hq,?_⟩
  filter_upwards [h.eventually_lt_const hp,
    (((price_limit ((1/2)^i * β)).mul_const B).const_mul (major C)).eventually_lt_const he]
    with d hd hl P hP F
  obtain ⟨sm,le⟩ := estimate (by positivity) hρ hβ hq hd hB mom (coeff_bound hC hβ hρ hr hP) F
  exact ⟨sm,le.trans_lt hl⟩

theorem cauchy {R M : ℝ} {g : ℂ → ℂ} (hr : 0 < R)
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hm : ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ ≤ M) (k : ℕ) :
    ‖Jet.coeffAt g k‖ ≤ M/R^k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hg hm
  unfold Jet.coeffAt
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

/-- The logarithm truncated in the second variable, followed by exponentiation. -/
def cutoff (g : ℂ → ℂ) (J : ℕ) (v : ℂ) :=
  Complex.exp (∑ i ∈ Finset.range (J+1), Jet.coeffAt g i * v^i)

theorem cutoff_bound {g : ℂ → ℂ} {M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hg : DiffContOnCl ℂ g (ball 0 (4/β))) (hm : ∀ z ∈ sphere (0:ℂ) (4/β), ‖g z‖ ≤ M)
    (J : ℕ) (v : ℂ) (hv : v ∈ sphere (0:ℂ) (2/β)) :
    ‖cutoff g J v‖ ≤ Real.exp (M*2) := by
  have e : ‖v‖ = 2/β := by simpa using mem_sphere_iff_norm.mp hv
  rw [cutoff,Complex.norm_exp,Real.exp_le_exp]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  have le (i : ℕ) : ‖Jet.coeffAt g i * v^i‖ ≤ M * (1/2:ℝ)^i := by
    rw [norm_mul,norm_pow,e]
    refine (mul_le_mul_of_nonneg_right (cauchy (by positivity) hg hm i) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_assoc,← div_pow]
    have h : 2/β / (4/β) = (1/2:ℝ) := by field_simp; ring
    rw [h]
  apply (Finset.sum_le_sum (fun i _ => le i)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hM
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (h.sum_le_tsum _ (by intros; positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

def family (g : ℂ → ℂ → ℂ) (J l : ℕ) (s : ℂ) := Jet.coeffAt (cutoff (g s) J) l

/-- The constant is uniform over all truncation orders, assuming a
bound on the untruncated logarithm and analyticity of the coefficient rows. -/
theorem cauchy_envelope {M R : ℝ} (hβ : 0 < β) (hr : 0 < R) (hM : 0 ≤ M)
    (g : ℂ → ℂ → ℂ)
    (hg : ∀ s ∈ sphere (0:ℂ) R, DiffContOnCl ℂ (g s) (ball 0 (4/β)))
    (hm : ∀ s ∈ sphere (0:ℂ) R, ∀ v ∈ sphere (0:ℂ) (4/β), ‖g s v‖ ≤ M)
    (J : ℕ) (ha : ∀ l, DiffContOnCl ℂ (family g J l) (ball 0 R)) (l k : ℕ) :
    ‖Jet.coeffAt (family g J l) k‖ ≤ Real.exp (M*2)*(β/2)^l/R^k := by
  apply cauchy hr (ha l)
  intro s hs
  have hol : Differentiable ℂ (cutoff (g s) J) := by
    unfold cutoff
    fun_prop
  have h := cauchy (by positivity : 0 < 2/β) hol.diffContOnCl
    (cutoff_bound hβ hM (hg s hs) (hm s hs) J) l
  exact h.trans_eq (by rw [div_eq_mul_inv,← inv_pow,inv_div])

end Correction
end TQ
end
