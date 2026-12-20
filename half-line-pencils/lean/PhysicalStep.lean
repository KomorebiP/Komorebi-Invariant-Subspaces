module
public import RowTransport
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
variable {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H : ℕ} {σ : ℕ → ℂ}


theorem base_norm (c : Cut) (hρ : 0 < ρ) (ψ : Functional) (f : ℂ → ℂ)
    (he : ∀ x : Space, chi (c.basis hρ) f c.m x = ψ (Cut.project (c.basis hρ) c.m x)) :
    ‖chi (c.basis hρ) f c.m‖ ≤ ‖ψ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [he]
  refine (ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  rw [Cut.basis,c.reassemble hρ (c.factor_pos hρ) le_rfl]
  split
  · exact x.norm_coe_le_norm i
  · rw [norm_zero];exact norm_nonneg _

def tolerance (C ξ : ℝ) := ξ/(8*C)

structure Physical (o : Old Ω) (L H : ℕ) (σ : ℕ → ℂ) (J : ℕ) (w : ℕ → ℝ)
    (β ε C ξ : ℝ) (c : Cut) (ρ : ℝ) (hρ : 0 < ρ) (η : ℝ) (d start : ℕ) where
  data : Result Ω o (kernelPoly (coupling H β σ) H)
    (maxOrder (coupling H β σ) H) J w β (tolerance C ξ) (ξ/4) c ρ hρ η d start
  tails : Tails L H σ ε d ((c.basis hρ).step d)
  front : Both (fun i j => joint d ((c.basis hρ).step d) (V H σ i j)) C
  reverse : Both (fun i j => joint d ((c.basis hρ).step d) (back H σ d i j)) C
  invert : let t := (c.basis hρ).step d
           substMatrix H t (back H σ d) * substMatrix H t (V H σ) = 1 ∧
           substMatrix H t (V H σ) * substMatrix H t (back H σ d) = 1
  close : CloseRows (pull (substMatrix H ((c.basis hρ).step d) (back H σ d)) data.data.g)
    (doubleRow H (chi (c.basis hρ) (negDet Ω o.u) c.m)) ξ

/-- Diagonals and uniform inverse bounds chosen before the provisional
weights. The truncation order is then chosen before the old cut. -/
theorem physical_step (hΩ : Differentiable ℂ Ω) (o : Old Ω) (hβ : 0 < β)
    (hε : 0 < ε) (hτ : 0 < τ) (hξ : 0 < ξ) :
    ∀ᶠ L : ℕ in atTop, ∃ H σ C, Diagonal (β/32) (min τ (1/L)) L H σ ∧ 1 ≤ C ∧
    ∀ w : ℕ → ℝ, (∀ i, 0 < w i) → (∀ i < H, w i = β/32) →
      (∀ᶠ i in atTop, w i = β) → ∀ᶠ J in atTop, H ≤ J ∧
      ∀ R : ℝ, 0 < R →
      ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < ξ/4 ∧ ρ*R < 1 ∧
      ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧
        c.P = o.P ∧ c.U = o.U ∧ c.massAt = mass o.l o.p 0 ∧
        ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
        ∀ᶠ d in atTop, ∀ start, Nonempty (Physical o L H σ J w β ε C ξ c ρ hρ η d start) := by
  filter_upwards [with_tails hΩ o hβ hε hτ (show 0 < ξ/4 by positivity)] with l h
  obtain ⟨N,s,diag,step⟩ := h
  have hN : 0 < N := by have := diag.length;omega
  obtain ⟨b,C,hb,hC,inv⟩ := uniform_V o hN s
  have pos : 0 < C := one_pos.trans_le hC
  refine ⟨N,s,C,diag,hC,?_⟩
  intro w hw he hl
  have k : 0 < tolerance C ξ := by unfold tolerance;positivity
  obtain ⟨a,ha,row⟩ := late_rows o s hN hβ hw he hl k
    (show 0 < ‖o.ψ‖ + ξ/4 by positivity)
  filter_upwards [row,eventually_ge_atTop N] with J hj hJ
  refine ⟨hJ,?_⟩
  intro R hR
  obtain ⟨ρ,hρ,hsmall,hR',late⟩ := step J hJ w hw hl _ k (max R (1/min a b)) (by positivity)
  have cap : ρ ≤ min a b := by
    have h := (mul_le_mul_of_nonneg_left (le_max_right R (1/min a b)) hρ.le).trans hR'.le
    rw [← mul_div_assoc,mul_one,div_le_one (lt_min ha hb)] at h
    exact h
  refine ⟨ρ,hρ,hsmall,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le) hR',?_⟩
  filter_upwards [late] with n hn
  obtain ⟨c,hm,hP,hU,hc,fn⟩ := hn
  refine ⟨c,hm,hP,hU,hc,?_⟩
  intro η₀ h₀
  obtain ⟨η,hη,hη₀,hηβ,last⟩ := fn η₀ h₀
  refine ⟨η,hη,hη₀,hηβ,?_⟩
  filter_upwards [last] with d hd start
  obtain ⟨r⟩ := hd.2 start
  let F := c.basis hρ
  let t := F.step d
  let f := negDet Ω o.u
  have p : Near o (min a b) d t := ⟨c,hP,hU,hc,r.larger,ρ,hρ,cap,Or.inl rfl⟩
  have q : Near o (min a b) d (flip d t) := ⟨c,hP,hU,hc,r.larger,ρ,hρ,cap,Or.inr rfl⟩
  obtain ⟨front,back'⟩ := inv d t (p.mono (min_le_right _ _)) (q.mono (min_le_right _ _))
  have nilp : t^d = 0 := F.nilpotent (c.pos.trans r.larger)
  refine ⟨⟨r,hd.1,front,back',inverse_at hN s t nilp,?_⟩⟩
  have old : ‖chi F f d‖ ≤ ‖o.ψ‖ + ξ/4 := by
    have le := base_norm c hρ o.ψ f r.prev
    have lt := r.close
    exact (norm_le_norm_sub_add (chi F f d) (chi F f c.m)).trans
      ((add_le_add lt.le le).trans_eq (add_comm _ _))
  have head := hj d F f (p.mono (min_le_left _ _)) old
  have a₁ := CloseRows.add (g := r.data.g) (r := 2*tolerance C ξ) r.data.distance head
  have a₂ := recovery hN hC back' nilp a₁
  have a₃ := a₂.add (double_close hN r.close)
  have hcst : C * (2*tolerance C ξ + tolerance C ξ) + ξ/4 < ξ := by
    unfold tolerance
    field_simp
    linarith
  exact ⟨a₃.1,a₃.2.trans hcst⟩

def action (A : BlockMatrix H) (x : Blocks) (i : ℕ) : Space :=
  if hi : i ≤ H then ∑ j : Fin (H+1), A ⟨i,by omega⟩ j (x j.val)
  else x i

theorem action_at (A : BlockMatrix H) (x : Blocks) (i : Fin (H+1)) :
    action A x i.val = ∑ j : Fin (H+1), A i j (x j.val) := by
  rw [action,dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem action_id (x : Blocks) :
    action (1:BlockMatrix H) x = x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change action (1:BlockMatrix H) x k.val = x k.val
    rw [action_at,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [Matrix.one_apply,ite_eq_left rfl];rfl
    · intro j _ h
      rw [Matrix.one_apply,ite_eq_right h.symm,zero_apply]
  · rw [action,dite_eq_right hi]

theorem action_mul (A B : BlockMatrix H) (x : Blocks) :
    action A (action B x) = action (A*B) x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change action A (action B x) k.val = action (A*B) x k.val
    simp only [action_at,Matrix.mul_apply,sum_apply,map_sum,mul_apply_eq_comp]
    rw [Finset.sum_comm]
  · simp [action,hi]

def changeOfBasis (A B : BlockMatrix H) (h : B*A=1 ∧ A*B=1) :
    Blocks ≃ₗ[ℂ] Blocks where
  toFun := action A
  invFun := action B
  left_inv x := by rw [action_mul,h.1,action_id]
  right_inv x := by rw [action_mul,h.2,action_id]
  map_add' x y := by
    funext i
    simp only [action,Pi.add_apply]
    split
    · simp [map_add,Finset.sum_add_distrib]
    · rfl
  map_smul' z x := by
    funext i
    simp only [action,Pi.smul_apply,RingHom.id_apply]
    split
    · simp [map_smul,Finset.smul_sum]
    · rfl

theorem transport_sum (A : BlockMatrix H) (g : ℕ → Functional) (x : Blocks)
    {z : ℂ} (hz : HasSum (fun i => g i (action A x i)) z) :
    HasSum (fun i => pull A g i (x i)) z := by
  have head : ∑ i ∈ Finset.range (H+1), g i (action A x i) =
      ∑ i ∈ Finset.range (H+1), pull A g i (x i) := by
    rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simp only [action_at,map_sum,pull_on,sum_apply,ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
  have same (i : ℕ) : g (i+(H+1)) (action A x (i+(H+1))) =
      pull A g (i+(H+1)) (x (i+(H+1))) := by
    simp only [pull,action,dite_eq_right (by omega : ¬ i+(H+1) ≤ H)]
  apply (hasSum_nat_add_iff' (H+1)).mp
  have h := (hasSum_nat_add_iff' (H+1)).mpr hz
  simp only [head,same] at h
  exact h

theorem copies (σ : ℕ → ℂ) (t : Op Space) (x : Space) :
    action (substMatrix H t (V H σ)) (slot 0 x) = slot 0 x + slot H x := by
  funext i
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    change action (substMatrix H t (V H σ)) (slot 0 x) k.val = _
    rw [action_at,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp only [subst_entry,V,Matrix.of_apply,Fin.val_zero,pow_zero,Matrix.one_apply,
        Fin.ext_iff,Fin.val_last,slot,ite_true,Pi.add_apply,map_add,add_apply]
      change aeval t (if i = 0 then 1 else 0) x + aeval t (if i = H then 1 else 0) x =
        (if i = 0 then x else 0) + if i = H then x else 0
      split_ifs <;> simp
    · intro j _ hj
      have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      rw [slot,ite_eq_right h,map_zero]
  · rw [action,dite_eq_right hi]
    simp [slot,show i ≠ H by omega]

namespace Physical
variable {o : Old Ω} {J d start : ℕ} {w : ℕ → ℝ} {C η : ℝ}
    {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ J w β ε C ξ c ρ hρ η d start)

def change := changeOfBasis (substMatrix H ((c.basis hρ).step d) (V H σ))
  (substMatrix H ((c.basis hρ).step d) (back H σ d)) P.invert
def S := conjugated P.change (c.basis hρ) (amp η ρ d) P.data.data.u d
def transported :=
  pull (substMatrix H ((c.basis hρ).step d) (back H σ d)) P.data.data.g

theorem moment (i : ℕ) :
    let y := (c.basis hρ).x 0
    let u := update o.u (xi (kernelPoly (coupling H β σ) H) J)
      (maxOrder (coupling H β σ) H) d η ρ
    HasSum (fun j => P.transported j ((P.S ^ i) (slot 0 y + slot H y) j))
      (coeffAt (negDet Ω u) (i+1)) := by
  intro y u
  rw [← copies σ ((c.basis hρ).step d)]
  exact transport_sum (substMatrix H ((c.basis hρ).step d) (back H σ d)) P.data.data.g
    ((P.S^i) (P.change (slot 0 y))) (P.data.realize P.change i)

theorem power (x : Blocks) (hx : ∀ j, ∀ k ≥ d, x j k = 0) :
    (P.S ^ d) (P.change x) = (amp η ρ d : ℂ) • P.change (blockMove P.data.data.u x) :=
  P.data.power P.change x hx

theorem old_moment (i : ℕ) (hi : i+1+maxOrder (coupling H β σ) H < d) :
    let y := (c.basis hρ).x 0
    HasSum (fun j => P.transported j ((P.S ^ i) (slot 0 y + slot H y) j))
      (coeffAt (negDet Ω o.u) (i+1)) := by
  rw [← P.data.keep (i+1) hi]
  exact P.moment i

end Physical

end Krylov
end TQ.Bands
end
