module
public import InterpolatedRows
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Shift
abbrev Blocks := ℕ → Space

def slot (j : ℕ) (x : Space) : Blocks := fun k => if k = j then x else 0

def blockMove (u : ℕ → ℝ) (x : Blocks) : Blocks
  | 0 => 0
  | j+1 => (u j : ℂ) • x j

def blockMap (F : Frame) (ε : ℝ) (u : ℕ → ℝ) (d : ℕ) (x : Blocks) : Blocks
  | 0 => F.step d (x 0)
  | j+1 => F.step d (x (j+1)) + ((ε:ℂ) * (u j:ℂ) * F.r (d-1) (x j)) • F.x 0

def coupled (F : Frame) (ε : ℝ) (u : ℕ → ℝ) (d : ℕ) : Module.End ℂ Blocks where
  toFun := blockMap F ε u d
  map_add' := by
    intro x y
    funext i
    cases i <;> simp [blockMap,mul_add,add_smul]
    abel
  map_smul' := by
    intro z x
    funext i
    cases i <;> simp [blockMap,smul_add,smul_smul,mul_left_comm]

variable (F : Frame) (ε : ℝ) (u : ℕ → ℝ) {d : ℕ}

theorem slot_smul (j : ℕ) (x : Space) (z : ℂ) : slot j (z • x) = z • slot j x := by
  funext k
  by_cases h : k = j <;> simp [slot,h]

theorem point_step (d j : ℕ) (x : Space) :
    coupled F ε u d (slot j x) =
      slot j (F.step d x) +
        slot (j+1) (((ε:ℂ) * (u j:ℂ) * F.r (d-1) x) • F.x 0) := by
  funext k
  change blockMap F ε u d _ k = _
  cases k with
  | zero => simp [blockMap,slot,apply_ite (F.step d)]
  | succ k =>
    by_cases h : k = j
    · subst k
      simp [blockMap,slot]
    · simp [blockMap,slot,h,apply_ite (F.step d)]

theorem within_step (j : ℕ) {i : ℕ} (hi : i+1 < d) :
    coupled F ε u d (slot j (F.x i)) = slot j (F.x (i+1)) := by
  rw [point_step,F.step_on,ite_eq_left hi,Frame.dual,MatchSpace.spike,
    ite_eq_right (by omega),mul_zero,zero_smul]
  funext k
  simp [slot]

theorem boundary_step (hd : 0 < d) (j : ℕ) :
    coupled F ε u d (slot j (F.x (d-1))) =
      ((ε:ℂ) * (u j:ℂ)) • slot (j+1) (F.x 0) := by
  rw [point_step,F.step_on,ite_eq_right (by omega),Frame.dual,MatchSpace.spike,
    ite_eq_left rfl,mul_one,slot_smul]
  funext k
  simp [slot]

theorem within_pow (j i n : ℕ) (hi : i+n < d) :
    (coupled F ε u d ^ n) (slot j (F.x i)) = slot j (F.x (i+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),within_step F ε u j (by omega),Nat.add_assoc]

theorem block_power (j i : ℕ) (hi : i < d) :
    (coupled F ε u d ^ d) (slot j (F.x i)) =
      ((ε:ℂ) * (u j:ℂ)) • slot (j+1) (F.x i) := by
  let n := d-1-i
  have h : i+n = d-1 := by unfold n;omega
  have e (A : Module.End ℂ Blocks) : A ^ d = A ^ i * (A * A ^ n) := by
    rw [← pow_succ',← pow_add,show i+(n+1)=d by omega]
  rw [e,Module.End.mul_apply,Module.End.mul_apply,within_pow _ _ _ _ _ _ (by omega),h,
    boundary_step _ _ _ (by omega),map_smul,within_pow _ _ _ _ _ _ (by omega),zero_add]

theorem cross (hd : 0 < d) (j : ℕ) :
    (coupled F ε u d ^ (j*d)) (slot 0 (F.x 0)) =
      ((ε:ℂ)^j * (product u j : ℂ)) • slot j (F.x 0) := by
  induction j with
  | zero => simp [product]
  | succ j ih =>
    rw [Nat.succ_mul,add_comm,pow_add,Module.End.mul_apply,ih,map_smul,
      block_power _ _ _ _ _ hd,smul_smul,pow_succ,product,product,Finset.prod_range_succ]
    push_cast
    congr 1
    ring

theorem block_orbit (j i : ℕ) (hi : i < d) :
    (coupled F ε u d ^ (j*d+i)) (slot 0 (F.x 0)) =
      ((ε:ℂ)^j * (product u j : ℂ)) • slot j (F.x i) := by
  rw [add_comm,pow_add,Module.End.mul_apply,cross _ _ _ (by omega),map_smul,
    within_pow _ _ _ _ _ _ (by omega),zero_add]

theorem block_on_span (j : ℕ) (y : Space)
    (hy : Cut.project F d y = y) :
    (coupled F ε u d ^ d) (slot j y) =
      ((ε:ℂ) * (u j:ℂ)) • slot (j+1) y := by
  have decomp (k) : slot k y =
      ∑ i ∈ Finset.range d, F.r i y • slot k (F.x i) := by
    funext b
    rw [Finset.sum_apply]
    by_cases h : b = k
    · simpa [slot,h,Cut.project] using hy.symm
    · simp [slot,h]
  rw [decomp j,decomp (j+1),map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [map_smul,block_power _ _ _ _ _ (Finset.mem_range.mp hi),smul_comm]

theorem causal (d n m : ℕ) {x y : Blocks} (eq : ∀ i < m, x i = y i) :
    ∀ i < m, (coupled F ε u d ^ n) x i = (coupled F ε u d ^ n) y i := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro i hi
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    change blockMap F ε u d _ i = blockMap F ε u d _ i
    cases i with
    | zero => rw [blockMap,blockMap,ih 0 hi]
    | succ i => rw [blockMap,blockMap,ih (i+1) hi,ih i (by omega)]

/-- Each d-step path crosses exactly one boundary. No convergence
of the input block sequence is required. -/
theorem exact_power {x : Blocks} (hx : ∀ j, Cut.project F d (x j) = x j) :
    (coupled F ε u d ^ d) x = (ε:ℂ) • blockMove u x := by
  funext k
  let y := ∑ j ∈ Finset.range (k+1), slot j (x j)
  have eq (i) (hi : i < k+1) : x i = y i := by
    simp [y,Finset.sum_apply,slot,hi]
  rw [causal F ε u d d (k+1) eq k (by omega)]
  unfold y
  rw [map_sum,Finset.sum_apply]
  simp_rw [fun j => block_on_span F ε u j (x j) (hx j)]
  cases k with
  | zero => simp [blockMove,slot]
  | succ k =>
    simp [blockMove,slot,smul_smul,smul_ite]
    rw [← Complex.ofReal_mul,Complex.coe_smul]

theorem cut_power {ρ τ : ℝ} (c : Cut) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hd : c.m ≤ d) (x : Blocks) (hx : ∀ j, ∀ k ≥ d, x j k = 0) :
    (coupled (c.prolong hρ hτ) ε u d ^ d) x = (ε:ℂ) • blockMove u x := by
  apply exact_power
  intro j
  ext i
  rw [c.reassemble hρ hτ hd]
  split
  · rfl
  · exact (hx j i (by omega)).symm

/-- V is a change of block coordinates. The algebraic identities in
this file do not require a norm on the full product space. -/
def conjugated (V : Blocks ≃ₗ[ℂ] Blocks) (F : Frame) (ε : ℝ) (u : ℕ → ℝ) (d : ℕ) :=
  V.toLinearMap * coupled F ε u d * V.symm.toLinearMap

theorem conjugated_power (V : Blocks ≃ₗ[ℂ] Blocks) (d n : ℕ) (x : Blocks) :
    (conjugated V F ε u d ^ n) (V x) = V ((coupled F ε u d ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp [conjugated,Module.End.mul_apply]

theorem conjugated_shift (V : Blocks ≃ₗ[ℂ] Blocks) {ρ τ : ℝ} (c : Cut)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hd : c.m ≤ d) (x : Blocks)
    (hx : ∀ j, ∀ k ≥ d, x j k = 0) :
    (conjugated V (c.prolong hρ hτ) ε u d ^ d) (V x) = (ε:ℂ) • V (blockMove u x) := by
  rw [conjugated_power,cut_power ε u c hρ hτ hd x hx,map_smul]

variable {F : Frame} {f : ℂ → ℂ} {p : Two} {a start : ℕ} {w : ℕ → ℝ} {η ρ β κ : ℝ}

theorem Interpolation.row_sum (I : Interpolation F f p a d η ρ β κ w start)
    {x : Blocks} {M : ℝ} (h : ∀ j, ‖x j‖ ≤ M) :
    Summable (fun j => I.g j (x j)) :=
  Summable.of_norm_bounded (I.finite.mul_right M) (fun j =>
    ((I.g j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)))

/-- With f = -G the updated moments have positive sign. This is the
actual orbit of the conjugated coupled operator at every Taylor order. -/
theorem Interpolation.realizes (I : Interpolation F f p a d η ρ β κ w start)
    (hd : 0 < d) (V : Blocks ≃ₗ[ℂ] Blocks) (n : ℕ) :
    let S := conjugated V F (amp η ρ d) I.u d
    let x := V (slot 0 (F.x 0))
    HasSum (fun j => I.g j (V.symm ((S^n) x) j))
      (coeffAt (newFun f p (amp η ρ d) d) (n+1)) := by
  dsimp only
  obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < d ∧ n = j*d+i :=
    ⟨n/d,n%d,Nat.mod_lt _ hd,by rw [Nat.mul_comm,Nat.div_add_mod]⟩
  simp_rw [conjugated_power,LinearEquiv.symm_apply_apply,block_orbit _ _ _ j i hi]
  rw [← I.moment j i hi]
  convert hasSum_ite_eq j (((amp η ρ d : ℂ)^j * (product I.u j : ℂ)) * I.g j (F.x i)) using 1
  funext k
  by_cases e : k = j
  · subst k
    simp only [Pi.smul_apply,slot,ite_true,map_smul,smul_eq_mul]
  · simp [slot,e]

end Bands
end TQ
end
