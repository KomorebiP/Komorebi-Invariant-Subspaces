module
public import OuterShift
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
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


def signAt (H i : ℕ) : ℂ := if i = 0 then -1 else if i = H then 1 else 0

def signed (H : ℕ) (a : Op Space) (x : Blocks) : Blocks :=
  fun i => signAt H i • a (x i)

def diagError (H : ℕ) (σ : ℕ → ℂ) (δ : ℝ) (a t : Op Space) (x : Blocks) : Blocks :=
  fun i => if i ≤ H then ((δ:ℂ) * σ i) • t (x i) - signAt H i • a (x i) else 0

theorem sign_zero (H : ℕ) : signAt H 0 = -1 := by simp [signAt]
theorem sign_last (hh : 0 < H) : signAt H H = 1 := by simp [signAt,hh.ne']
theorem sign_out {i : ℕ} (h : H < i) : signAt H i = 0 := by
  rw [signAt,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem diagonal_form (H : ℕ) (σ : ℕ → ℂ) (δ : ℝ) (a t : Op Space) (x : Blocks) :
    (δ:ℂ) • finiteAct (substMatrix H t (A H σ)) x - signed H a x =
      diagError H σ δ a t x + (δ:ℂ) • finiteAct (substMatrix H t (J H)) x := by
  funext i
  rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,diagError,signed]
  by_cases hi : i ≤ H
  · let k : Fin (H+1) := ⟨i,by omega⟩
    have e : finiteAct (substMatrix H t (A H σ)) x k.val =
        σ i • t (x i) + finiteAct (substMatrix H t (J H)) x k.val := by
      rw [finite_at,finite_at,A,map_add]
      simp only [Matrix.add_apply,add_apply,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · rw [subst_entry,Matrix.diagonal_apply,ite_eq_left rfl,map_mul,aeval_C,
          aeval_X,← Algebra.smul_def,smul_apply]
      · intro j _ h
        rw [subst_entry,Matrix.diagonal_apply,ite_eq_right h.symm,map_zero,zero_apply]
    change finiteAct (substMatrix H t (A H σ)) x i =
        σ i • t (x i) + finiteAct (substMatrix H t (J H)) x i at e
    rw [ite_eq_left hi,e,smul_add,smul_smul]
    abel
  · rw [ite_eq_right hi,sign_out (by omega : H < i),finiteAct,ite_eq_right hi,
      finiteAct,ite_eq_right hi,smul_zero,zero_smul,sub_self,add_zero]

theorem Jcost (t : Op Space) (H d : ℕ) :
    Both (fun i j => joint d t (J H i j)) 1 := by
  have nn : ‖(1:Op Space)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by rw [one_mul];exact le_rfl)
  have cost (i j : Fin (H+1)) : joint d t (J H i j) ≤ if i.val = j.val+1 then 1 else 0 := by
    rw [J,Matrix.of_apply,joint,evaluated,evaluated]
    split
    · rw [map_one,map_one,max_self];exact nn
    · rw [map_zero,map_zero,norm_zero,max_self]
  constructor
  · intro i
    refine (Finset.sum_le_sum (fun j _ => cost i j)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => if i.val = j+1 then (1:ℝ) else 0)]
    cases h : i.val with
    | zero => simp
    | succ k => simp [show k < H+1 by omega]
  · intro j
    refine (Finset.sum_le_sum (fun i _ => cost i j)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = j.val+1 then (1:ℝ) else 0),
      Finset.sum_ite_eq']
    split <;> norm_num

theorem diag_small {c : Cut} {b : ℝ} (hρ : 0 < ρ) (hd : c.m < d)
    (hδ : 0 < δ) (diag : Diagonal δ τ L H σ)
    (hp : 0 < M) (hm : τ*M ≤ b) (hr : ρ ≤ b)
    (hs : ‖(c.basis hρ).step d‖ ≤ M)
    (hc : ∀ x, Inside d x → size₁ d ((c.basis hρ).step d x) ≤ M*size₁ d x) :
    Small d (diagError H σ δ ((c.basis hρ).step c.m) ((c.basis hρ).step d)) b := by
  have hb := hρ.le.trans hr
  let t := (c.basis hρ).step d
  let a := (c.basis hρ).step c.m
  let err := diagError H σ δ a t
  have E : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hh : 0 < H := by have := diag.length;omega
  have diff (x : Blocks) (i : ℕ) :
      ‖err x i‖ ≤ b * ‖x i‖ ∧
      (Inside d (x i) → Inside d (err x i) ∧ size₁ d (err x i) ≤ b * size₁ d (x i)) := by
    have base : ‖c.change hρ d (x i)‖ ≤ b*‖x i‖ :=
      ((c.change hρ d).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((c.sup_change hρ hd).trans hr) (norm_nonneg _))
    have ink : Inside d (c.change hρ d (x i)) := by
      intro j hj
      rw [c.change_entry hρ hd,ite_eq_right (by omega),ite_eq_right (by omega)]
    have bc (h : Inside d (x i)) : size₁ d (c.change hρ d (x i)) ≤ b*size₁ d (x i) :=
      action_size _ (fun j _ => (c.col_change hρ hd d j).trans hr) h
    by_cases hi : i ≤ H
    · have e : err x i = ((δ:ℂ)*σ i) • t (x i) - signAt H i • a (x i) :=
        ite_eq_left hi
      rw [e]
      by_cases hi₀ : i = 0
      · rw [show (δ:ℂ)*σ i = -1 by rw [hi₀,diag.first,mul_neg,mul_inv_cancel₀ E],
          show signAt H i = -1 by rw [hi₀,sign_zero],neg_one_smul,neg_one_smul,
          show -t (x i) - -a (x i) = -c.change hρ d (x i) by
            change _ = -(t (x i) - a (x i)); abel,norm_neg]
        refine ⟨base,fun h => ⟨fun j hj => by simp [ink j hj],?_⟩⟩
        simpa [size₁] using bc h
      by_cases hiH : i = H
      · rw [show (δ:ℂ)*σ i = 1 by rw [hiH,diag.last,mul_inv_cancel₀ E],
          show signAt H i = 1 by rw [hiH,sign_last hh],one_smul,one_smul]
        exact ⟨base,fun h => ⟨ink,bc h⟩⟩
      have he : ‖(δ:ℂ)*σ i‖ * M ≤ b := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        exact (mul_le_mul_of_nonneg_right (diag.interior i (by omega) (by omega)) hp.le).trans hm
      rw [signAt,ite_eq_right hi₀,ite_eq_right hiH,zero_smul,sub_zero,norm_smul]
      refine ⟨?_,fun h => ⟨?_,?_⟩⟩
      · refine (mul_le_mul_of_nonneg_left ((t.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
      · intro j hj
        rw [BoundedContinuousFunction.smul_apply,show t (x i) j = 0 from
          step_inside c hρ hd.le _ _ hj,smul_zero]
      · rw [size_scale]
        refine (mul_le_mul_of_nonneg_left (hc _ h) (norm_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right he (pos _ _)
    · have e : err x i = 0 := ite_eq_right hi
      rw [e,norm_zero,size_zero]
      exact ⟨by positivity,fun _ => ⟨fun _ _ => rfl,mul_nonneg hb (pos _ _)⟩⟩
  intro x
  refine ⟨fun hx i => (diff x i).1.trans (mul_le_of_le_one_right hb (hx i)),?_⟩
  intro hx
  refine ⟨fun i => ((diff x i).2 (hx.1 i)).1,fun n => ?_⟩
  refine le_trans ?_ (mul_le_of_le_one_right hb (hx.2 n))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ((diff x i).2 (hx.1 i)).2

end Block
end Krylov
end TQ.Bands
end
