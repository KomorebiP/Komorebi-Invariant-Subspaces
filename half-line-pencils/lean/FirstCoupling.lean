module
public import InterpolationStep
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open Shift MatchSpace Separation Orbit

def ident : Rows where
  A := fun i j => if i=j then 1 else 0
  cap := 1
  pos := one_pos
  width := fun i => i+1
  finite i j h := ite_eq_right (by omega)
  rows n i := by
    simp [sectionMat,← Fin.ext_iff,apply_ite norm]
  cols n j := by
    simp [sectionMat,← Fin.ext_iff,apply_ite norm]

theorem ident_linear : ident.linear = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  change ident.apply x i = x i
  simp [Rows.apply,ident,ite_mul]

theorem base_cuts (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    ∃ c : Cut, c.m = 1*(n+1) ∧ c.massAt = mass w 1 0 ∧ c.P = ident ∧ c.U = ident := by
  have e : ident.linear * ident.linear = 1 := by rw [ident_linear,one_mul]
  refine ⟨⟨1*(n+1),by omega,ident,ident,e,e,?_,?_,?_,mass w 1 0,
    pre_pos hw 1 0⟩,rfl,rfl,rfl,rfl⟩
  all_goals intro i hi k hk; exact ite_eq_right (by omega)

theorem full_series {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun i => z^(i+1)*coeffAt f (i+1)) (f z - f 0) := by
  let b := fun i => z^i * coeffAt f i
  have hb : HasSum b (f z) := by
    refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun ?_
    intro k
    dsimp only [b,coeffAt]
    rw [smul_eq_mul,smul_eq_mul,sub_zero]
    ring
  apply (hasSum_nat_add_iff (f := b) 1).mpr
  simpa [b,coeffAt] using hb

theorem old_seed {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω) (u : ℂ[X]) :
    ∃ o : Old Ω, o.u = u ∧ o.P = ident ∧ o.U = ident ∧ o.p = 1 ∧
      o.l = weights (fun i => coeffAt (negDet Ω u) (i+1)) := by
  let m := fun i => coeffAt (negDet Ω u) (i+1)
  have hd : Tendsto (root m) atTop (𝓝 0) :=
    decay (fun z => (full_series (negDet_entire hΩ u) z).summable)
  obtain ⟨T,hT⟩ := Shift.build (wpos m) (weights_limit hd)
  obtain ⟨ψ,hψ⟩ := Shift.functional hT hd
  refine ⟨⟨u,ident,ident,ψ,1,one_pos,weights m,wpos m,weights_limit hd,?_,
    Eventually.of_forall (base_cuts _ (wpos m))⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro i
  apply Eq.trans _ (hψ i)
  congr 1
  ext j
  rw [Shift.orbit hT]
  change (mass (weights m) 1 0 i:ℂ) * ident.A j i = _
  simp [mass,ident,mul_ite]

theorem initial {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (c : ℕ → ℂ) (K : ℕ) :
    ∃ o : Old Ω, o.u = Jet.seed Ω c K ∧
      (∀ i ≤ K, o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i) = c i) ∧
      o.ψ ((mass o.l o.p 0 (K+1):ℂ) • columnVec o.P (K+1)) = 1 := by
  obtain ⟨o,hu,_⟩ := old_seed hΩ (Jet.seed Ω c K)
  refine ⟨o,hu,?_⟩
  simp_rw [o.coeff]
  apply Jet.moments hΩ h0 (fun j _ => congrArg (fun p : ℂ[X] => p.coeff j) hu)
  intro z
  have h := full_series (negDet_entire hΩ o.u) z
  convert h using 1
  rw [negDet,negDet,h0,hu,Jet.seed_zero h0,Complex.exp_zero]
  ring

/-- Polynomial block matrix, with positions numbered from zero
through H. The two endpoint coordinates are 0 and H. -/
abbrev Coupling := ℕ → ℕ → ℂ[X]

def col (Z : Coupling) (H : ℕ) : ℕ → ℕ → ℂ[X] :=
  Nat.rec (motive := fun _ => ℕ → ℂ[X])
    (fun i => if i = 0 ∨ i = H then 1 else 0)
    (fun _ prev i => ∑ j ∈ Finset.range (H+1), Z i j * prev j)

theorem col_zero (Z : Coupling) (H i : ℕ) :
    col Z H 0 i = if i = 0 ∨ i = H then 1 else 0 := rfl

theorem col_succ (Z : Coupling) (H l i : ℕ) :
    col Z H (l+1) i = ∑ j ∈ Finset.range (H+1), Z i j * col Z H l j := rfl

def entry (Z : Coupling) (H l : ℕ) :=
  C (1/2:ℂ) * (col Z H l 0 + col Z H l H)

def kernelPoly (Z : Coupling) (H : ℕ) :=
  segment (fun l => if l = 0 then 0 else entry Z H l) H

variable {Z : Coupling} {H a : ℕ} {β : ℝ}

def transition (Z : Coupling) (H : ℕ) (β : ℝ) :=
  ∀ i ≤ H, ∀ j ≤ H, (Z i j).eval 0 = if i = j+1 then ((β/32:ℝ):ℂ) else 0

def orderBound (Z : Coupling) (H a : ℕ) :=
  ∀ i ≤ H, ∀ j ≤ H, (Z i j).natDegree ≤ a

theorem col_order (ha : orderBound Z H a) (l i : ℕ) (hi : i ≤ H) :
    (col Z H l i).natDegree ≤ l*a := by
  induction l generalizing i with
  | zero => rw [col_zero];split <;> simp
  | succ l ih =>
    rw [col_succ,Nat.succ_mul,add_comm (l*a) a]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact natDegree_mul_le.trans (Nat.add_le_add (ha i hi j h) (ih j h))

theorem order_kernel (ha : orderBound Z H a) : graded a (kernelPoly Z H) := by
  apply graded_segment
  intro l _
  split
  · simp
  rw [entry]
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact (natDegree_add_le _ _).trans (max_le (col_order ha _ _ (Nat.zero_le _)) (col_order ha _ _ le_rfl))

theorem constant_zero (Z : Coupling) (H : ℕ) : (kernelPoly Z H).coeff 0 = 0 := by
  simp [kernelPoly,segment_coeff]

theorem col_slice (ht : transition Z H β) (l i : ℕ) (hi : i ≤ H) :
    (col Z H l i).eval 0 =
      if i = l ∨ i = H+l then ((β/32:ℝ):ℂ)^l else 0 := by
  induction l generalizing i with
  | zero => simp [col_zero,apply_ite (Polynomial.eval (0:ℂ))]
  | succ l ih =>
    rw [col_succ,eval_finsetSum]
    cases i with
    | zero =>
      rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero (fun j hj => by
        rw [eval_mul,ht 0 hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
          ite_eq_right (by omega),zero_mul])
    | succ i =>
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
      · rw [eval_mul,ht _ hi i (by omega),ite_eq_left rfl,ih i (by omega)]
        simp [mul_ite,pow_succ',← Nat.add_assoc]
      · intro j hj ne
        rw [eval_mul,ht _ hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
          ite_eq_right (by omega),zero_mul]

theorem kernel_slice (ht : transition Z H β) (hH : 0 < H) (v : ℂ) :
    fibre (kernelPoly Z H) 0 v = (((β/32:ℝ):ℂ)*v)^H / 2 := by
  rw [kernelPoly,segment_eval,Finset.sum_eq_single_of_mem H (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_right hH.ne',entry,eval_mul,eval_C,eval_add,col_slice ht _ _ (Nat.zero_le _),
      col_slice ht _ _ le_rfl,ite_eq_right (by omega),ite_eq_left (Or.inl rfl),mul_pow]
    ring
  · intro j hj ne
    by_cases h : j = 0
    · simp [h]
    rw [ite_eq_right h,entry,eval_mul,eval_add,col_slice ht _ _ (Nat.zero_le _),
      col_slice ht _ _ le_rfl,ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem kernel_length (Z : Coupling) (H : ℕ) : (kernelPoly Z H).natDegree ≤ H := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [kernelPoly,segment_coeff,ite_eq_right (by omega)]

def maxOrder (Z : Coupling) (H : ℕ) :=
  (Finset.range (H+1)).sup fun i =>
    (Finset.range (H+1)).sup fun j => (Z i j).natDegree

theorem bounded_order (Z : Coupling) (H : ℕ) : orderBound Z H (maxOrder Z H) := by
  intro i hi j hj
  exact le_trans (Finset.le_sup (f := fun j => (Z i j).natDegree) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hj))) (Finset.le_sup (f := fun i =>
      (Finset.range (H+1)).sup (fun j => (Z i j).natDegree)) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hi)))

/-- An instantiated first step for any finite polynomial coupling
with the specified value at zero. All prescribed moments, including
the added nonzero one, are checked for the resulting block operator. -/
theorem first_step {Ω : ℂ → ℂ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (b : ℕ → ℂ) (K : ℕ) (ht : transition Z H β) (hH : 0 < H) {J : ℕ} (hJ : H ≤ J)
    {w : ℕ → ℝ} (hβ : 0 < β) (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    {κ ξ : ℝ} (hk : 0 < κ) (hx : 0 < ξ) (R : ℝ) (hR : 0 < R) :
    ∃ o : Old Ω, o.u = Jet.seed Ω b K ∧
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < ξ ∧ ρ*R < 1 ∧
    ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧
      ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
      ∀ᶠ d in atTop, ∀ start, ∃ r : Result Ω o (kernelPoly Z H) (maxOrder Z H) J
        w β κ ξ c ρ hρ η d start, ∀ (V : Blocks ≃ₗ[ℂ] Blocks) (i : ℕ), i ≤ K+1 →
        let S := conjugated V (c.basis hρ) (amp η ρ d) r.data.u d
        let x := V (slot 0 ((c.basis hρ).x 0))
        HasSum (fun j => r.data.g j (V.symm ((S^i) x) j)) (if i = K+1 then 1 else b i) := by
  obtain ⟨o,hu,mom,mark⟩ := initial hΩ h0 b K
  obtain ⟨_,_,_,ρ,hρ,_,hξ,hr,late⟩ := interpolate_step hΩ o
    (order_kernel (bounded_order Z H)) (constant_zero Z H) ((kernel_length Z H).trans hJ)
    hβ hw ev (kernel_slice ht hH) hk hx R hR
  refine ⟨o,hu,ρ,hρ,hξ,hr,?_⟩
  filter_upwards [late] with n hn
  obtain ⟨c,hm,_,_,_,aux⟩ := hn
  refine ⟨c,hm,?_⟩
  intro η₀ h₀
  obtain ⟨η,hη,hη₀,hq,later⟩ := aux η₀ h₀
  refine ⟨η,hη,hη₀,hq,?_⟩
  filter_upwards [later,eventually_gt_atTop (K+2+maxOrder Z H)] with d hd big start
  obtain ⟨r⟩ := hd start
  refine ⟨r,?_⟩
  intro V i hi
  have h := r.realize V i
  rw [r.keep _ (by omega),← o.coeff] at h
  split
  next he => subst i;rw [mark] at h;exact h
  next he => rw [mom i (by omega)] at h;exact h

end Bands
end TQ
end
