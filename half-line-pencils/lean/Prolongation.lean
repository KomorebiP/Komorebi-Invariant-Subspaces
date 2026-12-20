module
public import LogUpdate
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open MatchSpace Separation Shift Orbit
abbrev Functional := Space →L[ℂ] ℂ
def atRow (i : ℕ) : Functional := BoundedContinuousFunction.evalCLM ℂ i
def atom (j : ℕ) := embed (spike j) 1 fun i => by
  simp only [spike]
  split <;> simp

theorem atRow_norm (i : ℕ) : ‖atRow i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul];exact x.norm_coe_le_norm i

def extract (U : Rows) (i : ℕ) : Functional :=
  ∑ k ∈ Finset.range (U.width i), U.A i k • atRow k

theorem extract_eval (U : Rows) (i : ℕ) (x : Space) :
    extract U i x = U.apply x i := by
  simp [extract,atRow,Rows.apply]

theorem extract_norm (U : Rows) (i : ℕ) : ‖extract U i‖ ≤ U.cap := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (U.row_bound i (U.width i)))
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (atRow_norm _)

def columnVec (P : Rows) (j : ℕ) : Space :=
  embed (fun i => P.A i j) P.cap fun i =>
    le_trans (Finset.single_le_sum (f := fun k => ‖P.A i k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))) (P.row_bound i (j+1))

theorem inverse_eval (P U : Rows) (hu : U.linear * P.linear = 1) (i j : ℕ) :
    extract U i (columnVec P j) = spike j i := by
  rw [extract_eval]
  have hc : ⇑(columnVec P j) = P.linear (spike j) := by
    funext k
    exact (P.spike_eq k j).symm
  rw [hc]
  change (U.linear * P.linear) (spike j) i = _
  rw [hu]
  rfl

/-- At a cut m, the first m columns of P and the first m rows of U
are supported on the first m coordinates. -/
structure Cut where
  m : ℕ
  pos : 0 < m
  P : Rows
  U : Rows
  undo : U.linear * P.linear = 1
  redo : P.linear * U.linear = 1
  block : ∀ i < m, ∀ k ≥ m, P.A i k = 0
  left : ∀ i < m, ∀ k ≥ m, P.A k i = 0
  right : ∀ i < m, ∀ k ≥ m, U.A i k = 0
  massAt : ℕ → ℝ
  mass_pos : ∀ i, 0 < massAt i

/-- A single family for all block lengths. At length d use the first d
vectors. Keeping the dependence on d out of this type makes the
uniformity required in (4.6) explicit. -/
structure Frame where
  x : ℕ → Space
  r : ℕ → Functional
  dual : ∀ i j, r i (x j) = spike j i

namespace Cut
variable (c : Cut) {ρ τ : ℝ}

def scale (ρ τ : ℝ) (i : ℕ) := if i < c.m then c.massAt i else ρ^i / τ

def primal (ρ τ : ℝ) (i : ℕ) :=
  (c.scale ρ τ i : ℂ) • (if i < c.m then columnVec c.P i else atom i)

def dualRow (ρ τ : ℝ) (i : ℕ) :=
  (c.scale ρ τ i : ℂ)⁻¹ • (if i < c.m then extract c.U i else atRow i)

theorem scale_pos (hρ : 0 < ρ) (hτ : 0 < τ) (i : ℕ) : 0 < c.scale ρ τ i := by
  unfold scale
  split
  · exact c.mass_pos _
  · positivity

theorem duality (hρ : 0 < ρ) (hτ : 0 < τ) (i j : ℕ) :
    c.dualRow ρ τ i (c.primal ρ τ j) = spike j i := by
  have he : (if i < c.m then extract c.U i else atRow i)
      (if j < c.m then columnVec c.P j else atom j) = spike j i := by
    split <;> split
    · exact inverse_eval _ _ c.undo i j
    · rw [extract_eval]
      change c.U.apply (spike j) i = _
      rw [Rows.spike_eq,c.right _ (by omega) _ (by omega),spike,ite_eq_right (by omega)]
    · change c.P.A i j = _
      rw [c.left _ (by omega) _ (by omega),spike,ite_eq_right (by omega)]
    · rfl
  rw [dualRow,primal,smul_apply,map_smul,he,smul_eq_mul,smul_eq_mul]
  by_cases e : i = j
  · subst i
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (c.scale_pos hρ hτ j).ne'),one_mul]
  · simp [spike,e]

def prolong (hρ : 0 < ρ) (hτ : 0 < τ) : Frame :=
  ⟨c.primal ρ τ,c.dualRow ρ τ,c.duality hρ hτ⟩

theorem uniform_bound (hρ : 0 < ρ) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, ‖(c.prolong hρ hτ).r i‖ ≤ D / ρ^i := by
  let D := ∑ i ∈ Finset.range c.m, ‖c.dualRow ρ τ i‖ * ρ^i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨D+τ,by positivity,fun i => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  change ‖c.dualRow ρ τ i‖ * ρ^i ≤ D+τ
  by_cases hi : i < c.m
  · exact le_trans (Finset.single_le_sum (f := fun k => ‖c.dualRow ρ τ k‖ * ρ^k)
      (fun k _ => by positivity) (Finset.mem_range.mpr hi)) (le_add_of_nonneg_right hτ.le)
  · rw [dualRow,ite_eq_right hi,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (c.scale_pos hρ hτ i),scale,ite_eq_right hi]
    calc
      _ ≤ (ρ^i / τ)⁻¹ * 1 * ρ^i := by gcongr; exact atRow_norm _
      _ = τ := by field_simp
      _ ≤ _ := le_add_of_nonneg_left hD

def ell := (c.massAt (c.m-1) : ℂ)⁻¹ • extract c.U (c.m-1)

theorem ell_pos : 0 < ‖c.ell‖ := by
  have h := c.duality zero_lt_one zero_lt_one (c.m-1) (c.m-1)
  have hm := c.pos
  have hi : c.m-1 < c.m := by omega
  simp only [dualRow,scale,ite_eq_left hi,spike,ite_true] at h
  have ht : c.ell (c.primal 1 1 (c.m-1)) = 1 := h
  have he := c.ell.le_opNorm (c.primal 1 1 (c.m-1))
  rw [ht,norm_one] at he
  by_contra! hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg (c.primal 1 1 (c.m-1)))]

def factor (ρ : ℝ) := ‖c.ell‖ * ρ^(c.m-1)
theorem factor_pos (hρ : 0 < ρ) : 0 < c.factor ρ := mul_pos c.ell_pos (pow_pos hρ _)

theorem tail_scale (hρ : 0 < ρ) (i : ℕ) (hi : c.m ≤ i) :
    c.scale ρ (c.factor ρ) i = ρ^(i-c.m+1) / ‖c.ell‖ := by
  have hm := c.pos
  have h : ρ^i = ρ^(i-c.m+1) * ρ^(c.m-1) := by rw [← pow_add,show i-c.m+1+(c.m-1)=i by omega]
  rw [scale,ite_eq_right (not_lt.mpr hi),factor,h,mul_div_mul_right _ _ (by positivity)]

end Cut

namespace Frame
variable (F : Frame) {d : ℕ}

def fit (d : ℕ) (a : ℕ → ℂ) : Functional :=
  ∑ i ∈ Finset.range d, a i • F.r i

theorem fit_at (a : ℕ → ℂ) {i : ℕ} (hi : i < d) :
    F.fit d a (F.x i) = a i := by
  simp [fit,dual,spike,mul_ite,hi]

theorem fit_bound {ρ D : ℝ}
    (h : ∀ i, ‖F.r i‖ ≤ D/ρ^i) (d : ℕ) (a : ℕ → ℂ) :
    ‖F.fit d a‖ ≤ D * ∑ i ∈ Finset.range d, ‖a i‖ / ρ^i := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)).trans_eq (by ring)

def step (d : ℕ) : Op Space :=
  ∑ i ∈ Finset.range (d-1), (F.r i).smulRight (F.x (i+1))

theorem step_on (d i : ℕ) :
    F.step d (F.x i) = if i+1 < d then F.x (i+1) else 0 := by
  simp [step,dual,spike,ite_smul,show i < d-1 ↔ i+1 < d by omega]

theorem power_on (d j n : ℕ) (hj : j < d) :
    (F.step d ^ n) (F.x j) = if j+n < d then F.x (j+n) else 0 := by
  induction n with
  | zero => simp [hj]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    split
    · rw [step_on,Nat.add_assoc]
    · rw [map_zero,ite_eq_right (by omega)]

theorem orbit {i : ℕ} (hi : i < d) :
    (F.step d ^ i) (F.x 0) = F.x i := by simpa [hi] using F.power_on d 0 i (by omega)

theorem nilpotent (hd : 0 < d) : F.step d ^ d = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply ContinuousLinearMap.ext
  intro x
  rw [pow_succ,mul_apply_eq_comp]
  have e : F.step (n+1) x =
      ∑ i ∈ Finset.range n, F.r i x • F.x (i+1) := by simp [step]
  rw [e,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_smul,power_on _ _ _ _ (by omega),ite_eq_right (by omega),smul_zero]
end Frame

namespace Cut
variable (c : Cut) {ρ τ : ℝ} {d : ℕ}

def project (F : Frame) (d : ℕ) (x : Space) :=
  ∑ j ∈ Finset.range d, F.r j x • F.x j

theorem component (hρ : 0 < ρ) (hτ : 0 < τ) (x : Space) (i j : ℕ) :
    (c.prolong hρ hτ).r j x * (c.prolong hρ hτ).x j i =
      if j < c.m then c.P.A i j * c.U.apply x j else x j * spike j i := by
  change c.dualRow ρ τ j x * c.primal ρ τ j i = _
  have hn : (c.scale ρ τ j : ℂ) ≠ 0 := by exact_mod_cast (c.scale_pos hρ hτ j).ne'
  rw [dualRow,primal,smul_apply,smul_eq_mul]
  split
  · rw [extract_eval]
    change (c.scale ρ τ j : ℂ)⁻¹ * c.U.apply x j * ((c.scale ρ τ j : ℂ) * c.P.A i j) = _
    field_simp
  · change (c.scale ρ τ j : ℂ)⁻¹ * x j * ((c.scale ρ τ j : ℂ) * spike j i) = _
    field_simp

theorem reassemble (hρ : 0 < ρ) (hτ : 0 < τ) (hd : c.m ≤ d) (x : Space) (i : ℕ) :
    project (c.prolong hρ hτ) d x i = if i < d then x i else 0 := by
  have H : project (c.prolong hρ hτ) d x i =
      ∑ j ∈ Finset.range d, (c.prolong hρ hτ).r j x * (c.prolong hρ hτ).x j i := by
    change atRow i (∑ j ∈ Finset.range d, (c.prolong hρ hτ).r j x • (c.prolong hρ hτ).x j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  rw [H]
  simp_rw [component c hρ hτ]
  by_cases hi : i < c.m
  · rw [ite_eq_left (hi.trans_le hd)]
    have e : c.P.apply (c.U.apply x) i = x i := by
      change (c.P.linear * c.U.linear) (⇑x) i = x i
      rw [c.redo]
      rfl
    let n := d+c.P.width i
    rw [c.P.eq _ i n (Nat.le_add_left _ _)] at e
    apply Eq.trans _ e
    calc
      _ = ∑ j ∈ Finset.range d, c.P.A i j * c.U.apply x j := by
        apply Finset.sum_congr rfl
        intro j _
        split
        · rfl
        · rw [c.block _ hi _ (by omega),spike,ite_eq_right (by omega),zero_mul,mul_zero]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _))
        intro j _ hj
        rw [Finset.mem_range] at hj
        rw [c.block _ hi _ (by omega),zero_mul]
  · have e : ∀ j, (if j < c.m then c.P.A i j * c.U.apply x j else x j * spike j i) =
        x j * spike j i := by
      intro j
      split
      · rw [c.left _ (by omega) _ (by omega),spike,ite_eq_right (by omega),zero_mul,mul_zero]
      · rfl
    simp_rw [e]
    simp [spike,mul_ite]

def OnHead (d : ℕ) (f : Functional) :=
  ∀ x y : Space, (∀ i < d, x i = y i) → f x = f y

theorem represent (hρ : 0 < ρ) (hτ : 0 < τ) (hd : c.m ≤ d)
    (f : Functional) (hf : OnHead d f) :
    f = (c.prolong hρ hτ).fit d (fun i => f ((c.prolong hρ hτ).x i)) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : f x = f (project (c.prolong hρ hτ) d x) := hf _ _ fun i hi => by
    rw [reassemble c hρ hτ hd,ite_eq_left hi]
  rw [h,project,map_sum]
  simp [Frame.fit,mul_comm]

/-- The coordinate inequality (4.6) with one constant for every larger
block, and with the actual powers of the prolonged operator. -/
theorem coordinates (hρ : 0 < ρ) :
    let F := c.prolong hρ (c.factor_pos hρ)
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ c.m, ∀ f : Functional, OnHead d f →
      ‖f‖ ≤ D * ∑ i ∈ Finset.range d, ‖f ((F.step d ^ i) (F.x 0))‖ / ρ^i := by
  intro F
  obtain ⟨D,hD,h⟩ := c.uniform_bound hρ (c.factor_pos hρ)
  refine ⟨D,hD,fun d hd f hf => ?_⟩
  have e := F.fit_bound h d (fun i => f (F.x i))
  rw [← c.represent hρ (c.factor_pos hρ) hd f hf] at e
  refine e.trans_eq (congrArg (D * ·) (Finset.sum_congr rfl fun i hi => ?_))
  rw [F.orbit (Finset.mem_range.mp hi)]

end Cut

namespace Cut
variable {d : ℕ} {f : Functional}

theorem OnHead.values (hf : OnHead d f) (x : Space) :
    f x = ∑ i ∈ Finset.range d, x i * f (atom i) := by
  have eq := hf x (∑ i ∈ Finset.range d, x i • atom i) (by
    intro k hk
    change x k = atRow k (∑ i ∈ Finset.range d, x i • atom i)
    rw [map_sum]
    have h (i : ℕ) : atRow k (x i • atom i) = x i * spike i k := by rw [map_smul]; rfl
    simp [h,spike,mul_ite,hk])
  simpa only [map_sum,map_smul,smul_eq_mul] using eq

theorem OnHead.l1 (hf : OnHead d f) :
    ‖f‖ = ∑ i ∈ Finset.range d, ‖f (atom i)‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro x
    rw [hf.values,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (norm_nonneg _)
  · let a := fun i => phase (f (atom i))
    let x := embed a 1 (fun i => phase_le _)
    have hn : ‖x‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun i => phase_le _
    have h := (f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
    rw [hf.values] at h
    change ‖∑ i ∈ Finset.range d, phase (f (atom i)) * f (atom i)‖ ≤ _ at h
    rw [real_sum] at h
    exact h

theorem prolong_supported (c : Cut) {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hd : c.m ≤ d) (a : ℕ → ℂ) : OnHead d ((c.prolong hρ hτ).fit d a) := by
  intro x y e
  have h (i : ℕ) (hi : i < d) : c.dualRow ρ τ i x = c.dualRow ρ τ i y := by
    rw [dualRow,smul_apply,smul_apply]
    congr 1
    split
    · rw [extract_eval,extract_eval,Rows.apply,Rows.apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k < d
      · rw [e k hk]
      · rw [c.right _ (by omega) _ (by omega),zero_mul,zero_mul]
    · exact e i hi
  simp only [Frame.fit,sum_apply,smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (a i • ·) (h i (Finset.mem_range.mp hi))

end Cut

end Bands
end TQ
end
