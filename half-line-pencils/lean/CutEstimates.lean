module
public import CoupledPowers
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Shift MatchSpace Separation
namespace Cut
variable (c : Cut) {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ}

def basis (h : 0 < ρ) := c.prolong h (c.factor_pos h)

def change (h : 0 < ρ) (d : ℕ) :=
  (c.basis h).step d - (c.basis h).step c.m

theorem old_last : (c.basis hρ).r (c.m-1) = c.ell := by
  have := c.pos
  change c.dualRow ρ (c.factor ρ) (c.m-1) = _
  rw [dualRow,scale,ite_eq_left (by omega),ite_eq_left (by omega)]
  rfl

theorem bridge (x : Space) :
    (c.basis hρ).r (c.m-1) x • (c.basis hρ).x (c.m-1+1) =
      ((ρ:ℂ) / (‖c.ell‖:ℂ) * c.ell x) • atom c.m := by
  have := c.pos
  rw [c.old_last hρ,Nat.sub_add_cancel (by omega)]
  change _ • c.primal ρ (c.factor ρ) c.m = _
  rw [primal,c.tail_scale hρ _ le_rfl,Nat.sub_self,zero_add,pow_one,
    ite_eq_right (lt_irrefl _),Complex.ofReal_div,smul_smul,mul_comm]

theorem follow (x : Space) (i : ℕ) (hi : c.m ≤ i) :
    (c.basis hρ).r i x • (c.basis hρ).x (i+1) =
      ((ρ:ℂ)*x i) • atom (i+1) := by
  change c.dualRow ρ (c.factor ρ) i x • c.primal ρ (c.factor ρ) (i+1) = _
  rw [dualRow,primal,smul_apply,ite_eq_right (by omega),ite_eq_right (by omega),
    smul_eq_mul,smul_smul]
  congr 1
  change ((c.scale ρ (c.factor ρ) i:ℂ)⁻¹ * x i) * _ = _
  rw [scale,scale,ite_eq_right (by omega),ite_eq_right (by omega)]
  have ht := c.factor_pos hρ
  push_cast
  rw [pow_succ]
  have h1 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h2 : (c.factor ρ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

theorem difference (hd : c.m < d) (x : Space) :
    c.change hρ d x =
      ((ρ:ℂ) / (‖c.ell‖:ℂ) * c.ell x) • atom c.m +
      ∑ i ∈ Finset.Ico c.m (d-1), ((ρ:ℂ)*x i) • atom (i+1) := by
  let F := c.basis hρ
  have hm := c.pos
  let b := fun i => F.r i x • F.x (i+1)
  have e : c.change hρ d x = ∑ i ∈ Finset.Ico (c.m-1) (d-1), b i := by
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    simp [change,Frame.step,b,F]
  rw [e,← Finset.add_sum_erase _ b
    (show c.m-1 ∈ Finset.Ico (c.m-1) (d-1) from Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)]
  have h : (Finset.Ico (c.m-1) (d-1)).erase (c.m-1) = Finset.Ico c.m (d-1) := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_Ico]
    omega
  rw [h]
  exact congrArg₂ (· + ·) (c.bridge hρ x)
    (Finset.sum_congr rfl fun i hi => c.follow hρ x i (Finset.mem_Ico.mp hi).1)

theorem ell_head : OnHead c.m c.ell := by
  intro x y h
  rw [ell,smul_apply,smul_apply,extract_eval,extract_eval,Rows.apply,Rows.apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < c.m
  · rw [h j hj]
  · have := c.pos
    rw [c.right _ (by omega) _ (by omega),zero_mul,zero_mul]

include hρ in
theorem scaled_ell (x : Space) :
    ‖(ρ:ℂ)/(‖c.ell‖:ℂ)*c.ell x‖ ≤ ρ*‖x‖ := by
  have he := c.ell_pos
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos he,abs_of_pos hρ]
  exact (mul_le_mul_of_nonneg_left (c.ell.le_opNorm x) (by positivity :
    0 ≤ ρ/‖c.ell‖)).trans_eq (by field_simp)

theorem change_entry (hd : c.m < d) (x : Space) (i : ℕ) :
    c.change hρ d x i =
    if i = c.m then (ρ:ℂ)/(‖c.ell‖:ℂ)*c.ell x else
      if c.m < i ∧ i < d then (ρ:ℂ)*x (i-1) else 0 := by
  change atRow i (c.change hρ d x) = _
  rw [c.difference hρ hd,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,show ∀ k, atRow i (atom k) = spike k i from fun _ => rfl]
  rw [spike]
  have h (k : ℕ) (hk : k ∈ Finset.Ico c.m (d-1)) :
      (ρ:ℂ) * x k * spike (k+1) i =
      if k = i-1 then (ρ:ℂ)*x k else 0 := by
    have := c.pos
    rw [Finset.mem_Ico] at hk
    simp [spike,mul_ite,show i = k+1 ↔ k = i-1 by omega]
  rw [Finset.sum_congr rfl h,Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  have := c.pos
  by_cases hi : i = c.m
  · simp [hi,show ¬ c.m ≤ c.m-1 by omega]
  · simp [hi,show (c.m ≤ i-1 ∧ i-1 < d-1) ↔ (c.m < i ∧ i < d) by omega]

theorem sup_change (hd : c.m < d) : ‖c.change hρ d‖ ≤ ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hρ.le
  intro x
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  rw [c.change_entry hρ hd]
  split
  · exact c.scaled_ell hρ x
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) hρ.le
  · rw [norm_zero];positivity

theorem atom_bound (i : ℕ) : ‖atom i‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k => by
    change ‖spike i k‖ ≤ _
    unfold spike
    split <;> simp

theorem col_change (hd : c.m < d) (n j : ℕ) :
    ∑ i ∈ Finset.range n, ‖c.change hρ d (atom j) i‖ ≤ ρ := by
  let k := if j < c.m then c.m else j+1
  have e (i) (hi : i ≠ k) : c.change hρ d (atom j) i = 0 := by
    rw [c.change_entry hρ hd]
    unfold k at hi
    split
    next he =>
      have hj : c.m ≤ j := by split at hi <;> omega
      have hx : c.ell (atom j) = c.ell 0 := by
        apply c.ell_head
        intro b hb
        exact ite_eq_right (by omega : ¬ b = j)
      rw [hx,map_zero,mul_zero]
    split
    next h =>
      have hne : i-1 ≠ j := by split at hi <;> omega
      change (ρ:ℂ)*spike j (i-1) = _
      rw [spike,ite_eq_right hne,mul_zero]
    · rfl
  by_cases hk : k ∈ Finset.range n
  · rw [Finset.sum_eq_single_of_mem k hk (fun i _ hi => by rw [e i hi,norm_zero])]
    exact ((c.change hρ d (atom j)).norm_coe_le_norm k).trans
      (((c.change hρ d).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (atom_bound j)).trans (c.sup_change hρ hd)))
  · rw [Finset.sum_eq_zero (fun i hi => by rw [e i (by rintro rfl;exact hk hi),norm_zero])]
    exact hρ.le

theorem row_change (hd : c.m < d) (n i : ℕ) :
    ∑ j ∈ Finset.range n, ‖c.change hρ d (atom j) i‖ ≤ ρ := by
  let g := fun j => c.change hρ d (atom j) i
  let y := ∑ j ∈ Finset.range n, phase (g j) • atom j
  have eval (b) : y b = if b < n then phase (g b) else 0 := by
    change atRow b (∑ j ∈ Finset.range n, phase (g j) • atom j) = _
    simp [map_sum,map_smul,show ∀ j, atRow b (atom j) = spike j b from fun _ => rfl,spike,mul_ite]
  have le : ‖y‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro b
    rw [eval]
    split
    · exact phase_le _
    · simp
  have he : c.change hρ d y i = ∑ j ∈ Finset.range n, phase (g j) * g j := by
    change atRow i (c.change hρ d y) = _
    unfold y
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul]
    rfl
  have h := (c.change hρ d y).norm_coe_le_norm i
  rw [he,real_sum] at h
  exact h.trans (((c.change hρ d).le_opNorm y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) le).trans (c.sup_change hρ hd)))

/-- The old shift prefix products in the admissible cut. -/
def old (l : ℕ → ℝ) (p : ℕ) := model c.P c.U l p

theorem head_action (l : ℕ → ℝ) (p : ℕ) (x : Space) (i : ℕ) (hi : i < c.m) :
    c.old l p x i =
      ∑ j ∈ Finset.range (c.m-1), c.P.A i (j+1) *
        ((gamma l p j : ℂ) * c.U.apply x j) := by
  let y := forward l p (c.U.apply x)
  have he : c.old l p x i = ∑ j ∈ Finset.range c.m, c.P.A i j * y j := by
    change c.P.apply y i = _
    rw [c.P.eq y i (c.m+c.P.width i) (Nat.le_add_left _ _)]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [c.block _ hi _ (by omega),zero_mul]
  rw [he]
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range (n+1), c.P.A i j * y j =
      ∑ j ∈ Finset.range n, c.P.A i (j+1) * ((gamma l p j:ℂ)*c.U.apply x j) := by
    intro n
    rw [Finset.sum_range_succ',show y 0 = 0 from rfl,mul_zero,add_zero]
    rfl
  simpa only [Nat.sub_add_cancel c.pos] using h (c.m-1)

theorem old_entry {p : ℕ} {l : ℕ → ℝ} (hm : c.massAt = Orbit.mass l p 0)
    (x : Space) (i j : ℕ) (hj : j < c.m-1) :
    (c.basis hρ).r j x * (c.basis hρ).x (j+1) i =
      c.P.A i (j+1) * ((gamma l p j : ℂ) * c.U.apply x j) := by
  change c.dualRow ρ (c.factor ρ) j x * c.primal ρ (c.factor ρ) (j+1) i = _
  simp only [dualRow,primal,scale,ite_eq_left (by omega : j < c.m),
    ite_eq_left (by omega : j+1 < c.m),smul_apply,
    smul_eq_mul,extract_eval]
  change _ * ((c.massAt (j+1):ℂ)*c.P.A i (j+1)) = _
  rw [hm,gamma,Complex.ofReal_div]
  ring

theorem compression {p : ℕ} {l : ℕ → ℝ} (hm : c.massAt = Orbit.mass l p 0)
    (x : Space) (i : ℕ) :
    (c.basis hρ).step c.m x i = if i < c.m then c.old l p x i else 0 := by
  have h : (c.basis hρ).step c.m x i = ∑ j ∈ Finset.range (c.m-1),
      c.P.A i (j+1) * ((gamma l p j:ℂ)*c.U.apply x j) := by
    change atRow i ((c.basis hρ).step c.m x) = _
    rw [Frame.step,sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ContinuousLinearMap.smulRight_apply,map_smul]
    exact c.old_entry hρ hm x i j (Finset.mem_range.mp hj)
  rw [h]
  split
  · exact (c.head_action _ _ _ i ‹_›).symm
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rw [c.left _ (by omega) _ (by omega),zero_mul]

theorem iterate_column (l : ℕ → ℝ) (p j : ℕ) :
    c.old l p (c.P.linear (spike j)) =
      (gamma l p j:ℂ) • c.P.linear (spike (j+1)) := by
  have hu : c.U.linear (c.P.linear (spike j)) = spike j := by
    change (c.U.linear*c.P.linear) (spike j) = _
    rw [c.undo]
    rfl
  have hf : forward l p (spike j) = (gamma l p j:ℂ) • spike (j+1) := by
    funext i
    cases i with
    | zero => simp [spike];rfl
    | succ i =>
      change (gamma l p i:ℂ)*spike j i = (gamma l p j:ℂ)*spike (j+1) (i+1)
      by_cases e : i = j <;> simp [spike,e]
  change c.P.linear (forward l p (c.U.linear (c.P.linear (spike j)))) = _
  rw [hu,hf,map_smul]

theorem old_orbit {p : ℕ} {l : ℕ → ℝ} (hm : c.massAt = Orbit.mass l p 0) (n : ℕ) :
    (c.old l p ^ n) (c.P.linear (spike 0)) =
      (c.massAt n:ℂ) • c.P.linear (spike n) := by
  induction n with
  | zero => simp [hm,Orbit.mass,product]
  | succ n ih =>
    have hn := c.mass_pos n
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,c.iterate_column,smul_smul]
    rw [gamma,← hm,← Complex.ofReal_mul,mul_div_cancel₀ _ hn.ne']

theorem extend_orbit {p : ℕ} {l : ℕ → ℝ} (hm : c.massAt = Orbit.mass l p 0)
    (hd : c.m ≤ d) (i : ℕ) (hi : i < c.m) :
    ⇑(((c.basis hρ).step d ^ i) ((c.basis hρ).x 0)) =
      (c.old l p ^ i) (c.P.linear (spike 0)) := by
  rw [Frame.orbit _ (hi.trans_le hd),c.old_orbit hm]
  change ⇑(c.primal ρ (c.factor ρ) i) = _
  rw [primal,scale,ite_eq_left hi,ite_eq_left hi]
  funext k
  change (c.massAt i:ℂ) * c.P.A k i = (c.massAt i:ℂ)*c.P.apply (spike i) k
  rw [Rows.spike_eq]

theorem boundary_loss {p : ℕ} {l : ℕ → ℝ} (hm : c.massAt = Orbit.mass l p 0)
    (k : ℕ) :
    ‖c.ell‖ * ‖(c.old l p ^ c.m) (c.P.linear (spike 0)) k‖ ≤
      c.U.cap * c.P.cap * gamma l p (c.m-1) := by
  rw [ell,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (c.mass_pos _),
    c.old_orbit hm,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (c.mass_pos _)]
  have hc : ‖c.P.linear (spike c.m) k‖ ≤ c.P.cap := by
    change ‖c.P.apply (spike c.m) k‖ ≤ _
    rw [Rows.spike_eq]
    exact le_trans (Finset.single_le_sum (f := fun j => ‖c.P.A k j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))) (c.P.row_bound _ (c.m+1))
  have hn := c.mass_pos (c.m-1)
  have ht := c.mass_pos c.m
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (extract_norm _ _) (by positivity))
    (mul_le_mul_of_nonneg_left hc ht.le) (by positivity) (mul_nonneg (by positivity) c.U.pos.le))
  rw [gamma,← hm,Nat.sub_add_cancel c.pos]
  exact le_of_eq (by ring)

end Cut

end Bands
end TQ
end
