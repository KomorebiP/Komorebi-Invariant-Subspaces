module
public import FirstCoupling
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

namespace Krylov
abbrev Square (H : ℕ) := Matrix (Fin (H+1)) (Fin (H+1)) ℂ[X]
variable {H : ℕ}
def J (H : ℕ) : Square H :=
  Matrix.of fun i j => if i.val = j.val+1 then 1 else 0
def A (H : ℕ) (σ : ℕ → ℂ) : Square H :=
  Matrix.diagonal (fun i => C (σ i.val) * X) + J H
def basis (H : ℕ) (σ : ℕ → ℂ) : Square H :=
  Matrix.of fun i j => (A H σ ^ j.val) i 0

def upper (M : Square H) := ∀ i j, j < i → M i j = 0
def unitUpper (M : Square H) := upper M ∧ ∀ i, M i i = 1
def inv (M : Square H) := ∑ j ∈ Finset.range (H+1), (1-M)^j
def W (H : ℕ) (σ : ℕ → ℂ) := basis H σ * J H * inv (basis H σ)

theorem Jrow (M : Square H) (i j : Fin (H+1)) :
    (J H * M) i j = if i.val = 0 then 0 else M ⟨i.val-1,by omega⟩ j := by
  rw [Matrix.mul_apply]
  split
  next h =>
    exact Finset.sum_eq_zero fun k _ => by
      rw [J,Matrix.of_apply,ite_eq_right (by omega),zero_mul]
  next h =>
    rw [Finset.sum_eq_single_of_mem (⟨i.val-1,by omega⟩ : Fin (H+1)) (Finset.mem_univ _)]
    · rw [J,Matrix.of_apply,ite_eq_left (by simp;omega),one_mul]
    · intro k _ hne
      have hne' : k.val ≠ i.val - 1 := fun e => hne (Fin.ext e)
      rw [J,Matrix.of_apply,ite_eq_right (by omega),zero_mul]

theorem Jpow (n : ℕ) (i j : Fin (H+1)) :
    (J H ^ n) i j = if i.val = j.val+n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp only [pow_zero,Matrix.one_apply,Fin.ext_iff,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ',Jrow]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ih]
      simp only [show i.val-1 = j.val+n ↔ i.val = j.val+(n+1) by omega]

theorem nil (H : ℕ) : J H ^ (H+1) = 0 :=
  Matrix.ext fun i j => by rw [Jpow,ite_eq_right (by omega)];rfl

theorem Arow (σ : ℕ → ℂ) (M : Square H) (i j : Fin (H+1)) :
    (A H σ * M) i j =
      C (σ i.val)*X*M i j + if i.val = 0 then 0 else M ⟨i.val-1,by omega⟩ j := by
  rw [A,add_mul,Matrix.add_apply,Matrix.diagonal_mul,Jrow]

theorem above (σ : ℕ → ℂ) (n : ℕ) (i : Fin (H+1)) (hi : n ≤ i.val) :
    (A H σ ^ n) i 0 = if i.val = n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp only [pow_zero,Matrix.one_apply,Fin.ext_iff,Fin.val_zero]
  | succ n ih =>
    have e := ih i (by omega)
    rw [ite_eq_right (by omega)] at e
    rw [pow_succ',Arow,e,mul_zero,zero_add,ite_eq_right (by omega),ih _ (by simp;omega)]
    simp only [show i.val-1 = n ↔ i.val = n+1 by omega]

theorem basis_upper (H : ℕ) (σ : ℕ → ℂ) : unitUpper (basis H σ) := by
  constructor
  · intro i j h
    rw [basis,Matrix.of_apply,above σ _ _ (by omega),ite_eq_right (by omega)]
  · intro i
    rw [basis,Matrix.of_apply,above σ _ _ le_rfl,ite_eq_left rfl]

theorem strict_pow {M : Square H} (h : unitUpper M) (n : ℕ) (i j : Fin (H+1))
    (hij : j.val < i.val+n) : ((1-M)^n) i j = 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero,Matrix.one_apply,ite_eq_right (by omega)]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right (by omega),h.1 _ _ hki,sub_zero,zero_mul]
    by_cases hki' : k = i
    · subst k
      rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_left rfl,h.2,sub_self,zero_mul]
    rw [ih k (by omega),mul_zero]

theorem inverse {M : Square H} (h : unitUpper M) :
    M * inv M = 1 ∧ inv M * M = 1 := by
  have he : (1-M)^(H+1) = 0 :=
    Matrix.ext fun i j => strict_pow h _ _ _ (by omega)
  have e : 1-M-1 = -M := by abel
  have u := mul_geom_sum (1-M) (H+1)
  have v := geom_sum_mul (1-M) (H+1)
  rw [e,he,zero_sub,neg_mul,neg_inj] at u
  rw [e,he,zero_sub,mul_neg,neg_inj] at v
  exact ⟨u,v⟩

theorem inverse_upper {M : Square H} (h : unitUpper M) : unitUpper (inv M) := by
  constructor
  · intro i j hij
    rw [inv,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => strict_pow h _ _ _ (by omega)
  · intro i
    rw [inv,Matrix.sum_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [pow_zero,Matrix.one_apply,ite_eq_left rfl]
    · intro k _ hk
      exact strict_pow h _ _ _ (by omega)

theorem Wpow (H : ℕ) (σ : ℕ → ℂ) (n : ℕ) :
    W H σ ^ n = basis H σ * J H ^ n * inv (basis H σ) := by
  obtain ⟨left,right⟩ := inverse (basis_upper H σ)
  induction n with
  | zero => simp [left]
  | succ n ih =>
    rw [pow_succ,ih,W,pow_succ]
    simp only [mul_assoc,← mul_assoc (inv (basis H σ)) (basis H σ),right,one_mul]

theorem Wnil (H : ℕ) (σ : ℕ → ℂ) : W H σ ^ (H+1) = 0 := by
  rw [Wpow,nil,mul_zero,zero_mul]

def reduce (H : ℕ) : Square H →+* Matrix (Fin (H+1)) (Fin (H+1)) ℂ :=
  RingHom.mapMatrix (evalRingHom 0)

theorem red_apply (M : Square H) (i j) : reduce H M i j = (M i j).eval 0 := rfl

theorem red_A (H : ℕ) (σ : ℕ → ℂ) : reduce H (A H σ) = reduce H (J H) := by
  apply Matrix.ext
  intro i j
  rw [red_apply,red_apply,A,Matrix.add_apply,Matrix.diagonal_apply,eval_add]
  split <;> simp

theorem red_basis (H : ℕ) (σ : ℕ → ℂ) : reduce H (basis H σ) = 1 := by
  apply Matrix.ext
  intro i j
  rw [red_apply,basis,Matrix.of_apply,← red_apply,map_pow,red_A,← map_pow,red_apply,Jpow]
  rw [Matrix.one_apply]
  simp only [Fin.val_zero,zero_add,Fin.ext_iff]
  split <;> simp

theorem red_W (H : ℕ) (σ : ℕ → ℂ) : reduce H (W H σ) = reduce H (J H) := by
  have h := congrArg (reduce H) (inverse (basis_upper H σ)).1
  rw [map_mul,red_basis,one_mul,map_one] at h
  rw [W,map_mul,map_mul,red_basis,h,one_mul,mul_one]

/-- Embed the finite matrix in the polynomial array for interpolation.
The diagonal input σ is measured in units of δ = β/32. -/
def coupling (H : ℕ) (β : ℝ) (σ : ℕ → ℂ) : Coupling := fun i j =>
  if hi : i ≤ H then
    if hj : j ≤ H then
      C ((β/32:ℝ):ℂ) * W H σ ⟨i,by omega⟩ ⟨j,by omega⟩
    else 0
  else 0

theorem at_zero (H : ℕ) (β : ℝ) (σ : ℕ → ℂ) :
    transition (coupling H β σ) H β := by
  intro i hi j hj
  rw [coupling,dite_eq_left hi,dite_eq_left hj,eval_mul,eval_C,← red_apply,red_W,red_apply,J,Matrix.of_apply]
  by_cases h : i = j+1 <;> simp [h]

theorem shift_col (M : Square H) (i j : Fin (H+1)) :
    (M * J H) i j = if h : j.val < H then M i ⟨j.val+1,by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (⟨j.val+1,by omega⟩ : Fin (H+1)) (Finset.mem_univ _)]
    · rw [J,Matrix.of_apply,ite_eq_left rfl,mul_one]
    · intro k _ hne
      rw [J,Matrix.of_apply,ite_eq_right (fun e => hne (Fin.ext e)),mul_zero]
  next h =>
    exact Finset.sum_eq_zero fun k _ => by rw [J,Matrix.of_apply,ite_eq_right (by omega),mul_zero]

theorem defect_aux (σ : ℕ → ℂ) (i j : Fin (H+1)) :
    ((A H σ - W H σ) * basis H σ) i j =
      if j.val = H then (A H σ ^ (H+1)) i 0 else 0 := by
  have ha : (A H σ * basis H σ) i j = (A H σ ^ (j.val+1)) i 0 := by
    rw [pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [sub_mul,W,mul_assoc _ (inv _), (inverse (basis_upper H σ)).2,mul_one,
    Matrix.sub_apply,ha,shift_col]
  split
  next h =>
    rw [basis,Matrix.of_apply,ite_eq_right (by omega : ¬ j.val = H)]
    exact sub_self _
  next h =>
    rw [sub_zero,show j.val = H by omega,ite_eq_left rfl]

/-- All the difference is in the last column. The term there is
the final, discarded iterate of the bidiagonal matrix. -/
theorem defect_col (σ : ℕ → ℂ) (i j : Fin (H+1)) :
    A H σ i j - W H σ i j =
      if j.val = H then (A H σ ^ (H+1)) i 0 else 0 := by
  have e : A H σ - W H σ =
      (A H σ - W H σ) * basis H σ * inv (basis H σ) := by
    rw [mul_assoc,(inverse (basis_upper H σ)).1,mul_one]
  rw [← Matrix.sub_apply,e,Matrix.mul_apply,Finset.sum_eq_single_of_mem
    (Fin.last H) (Finset.mem_univ _)]
  · rw [defect_aux,ite_eq_left (Fin.val_last _)]
    have ht := inverse_upper (basis_upper H σ)
    split
    next h =>
      have hj : j = Fin.last H := Fin.ext h
      rw [hj,ht.2,mul_one]
    next h =>
      rw [ht.1 _ _ (by rw [Fin.lt_def,Fin.val_last];omega),mul_zero]
  · intro k _ hk
    rw [defect_aux,ite_eq_right (fun h : k.val = H => hk (Fin.ext h)),zero_mul]

def V (H : ℕ) (σ : ℕ → ℂ) : Square H := Matrix.of fun i j =>
  (W H σ ^ j.val) i 0 + (W H σ ^ j.val) i (Fin.last H)

theorem V_zero (σ : ℕ → ℂ) (i j : Fin (H+1)) :
    reduce H (V H σ) i j =
      (if i.val = j.val then 1 else 0) + if i.val = H+j.val then 1 else 0 := by
  rw [red_apply,V,Matrix.of_apply,eval_add,← red_apply,← red_apply,map_pow,red_W,
    ← map_pow,red_apply,red_apply,Jpow,Jpow,Fin.val_last,Fin.val_zero,zero_add]
  split <;> split <;> simp

theorem transformed (σ : ℕ → ℂ) (i j : Fin (H+1)) :
    (inv (basis H σ) * V H σ) i j =
      (J H ^ j.val * inv (basis H σ)) i 0 +
      (J H ^ j.val * inv (basis H σ)) i (Fin.last H) := by
  have e : inv (basis H σ) * W H σ ^ j.val = J H ^ j.val * inv (basis H σ) := by
    rw [Wpow,← mul_assoc,← mul_assoc,(inverse (basis_upper H σ)).2,one_mul]
  rw [← e,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_add]; rfl

theorem lower (σ : ℕ → ℂ) (i j : Fin (H+1)) (h : i < j) :
    (inv (basis H σ) * V H σ) i j = 0 := by
  have h0 (k) : (J H ^ j.val * inv (basis H σ)) i k = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ => by rw [Jpow,ite_eq_right (by omega),zero_mul]
  rw [transformed,h0,h0,zero_add]

theorem intertwine (H : ℕ) (σ : ℕ → ℂ) :
    W H σ * V H σ = V H σ * J H := by
  apply Matrix.ext
  intro i j
  have e : (W H σ * V H σ) i j =
      (W H σ ^ (j.val+1)) i 0 + (W H σ ^ (j.val+1)) i (Fin.last H) := by
    rw [pow_succ',Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_add];rfl
  rw [e,shift_col]
  split
  · rfl
  · rw [show j.val = H by omega,Wnil,Matrix.zero_apply,Matrix.zero_apply,zero_add]

/-- The first-step construction with the explicit finite coupling.
The entries of σ are scaled by 1/δ. The scalar and algebraic part
works before the special diagonal is chosen for the norm estimates. -/
theorem concrete {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (b : ℕ → ℂ) (K : ℕ) (σ : ℕ → ℂ) (hH : 0 < H) {N : ℕ} (hN : H ≤ N)
    {β κ ξ : ℝ} {w : ℕ → ℝ} (hβ : 0 < β) (hw : ∀ i, 0 < w i)
    (ev : ∀ᶠ i in atTop, w i = β)
    (hk : 0 < κ) (hx : 0 < ξ) (R : ℝ) (hR : 0 < R) :
    let Z := coupling H β σ
    ∃ o : Old Ω, o.u = Jet.seed Ω b K ∧
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < ξ ∧ ρ*R < 1 ∧
    ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧
      ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
      ∀ᶠ d in atTop, ∀ start, ∃ r : Result Ω o (kernelPoly Z H) (maxOrder Z H) N
        w β κ ξ c ρ hρ η d start, ∀ (B : Blocks ≃ₗ[ℂ] Blocks) (i : ℕ), i ≤ K+1 →
        let S := conjugated B (c.basis hρ) (amp η ρ d) r.data.u d
        let x := B (slot 0 ((c.basis hρ).x 0))
        HasSum (fun j => r.data.g j (B.symm ((S^i) x) j)) (if i = K+1 then 1 else b i) :=
  first_step hΩ h0 b K (at_zero H β σ) hH hN hβ hw ev hk hx R hR

end Krylov

end Bands
end TQ
end
