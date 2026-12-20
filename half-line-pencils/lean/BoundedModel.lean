module
public import AdaptiveRun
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


namespace Budget

def Acts (T : Op Space) (R : Module.End ℂ Seq) := ∀ x : Space, ⇑(T x) = R x

theorem Acts.sub {T U : Op Space} {R S : Module.End ℂ Seq} (ht : Acts T R) (hu : Acts U S) :
    Acts (T-U) (R-S) := by
  intro x
  exact congrArg₂ (· - ·) (ht x) (hu x)

theorem Acts.scale {T : Op Space} {R : Module.End ℂ Seq} (ht : Acts T R) (z : ℂ) :
    Acts (z • T) (z • R) :=
  fun x => congrArg (z • ·) (ht x)

theorem Acts.pow {T : Op Space} {R : Module.End ℂ Seq} (ht : Acts T R) (k : ℕ) :
    Acts (T^k) (R^k) := by
  induction k with
  | zero => intro x;rw [pow_zero,pow_zero];rfl
  | succ k ih =>
    intro x
    rw [pow_succ',pow_succ',Module.End.mul_apply,mul_apply_eq_comp,ht,ih]

theorem Acts.strict {T : Op Space} {R : Module.End ℂ Seq} (ht : Acts T R) (h : Strict R ξ) :
    ‖T‖ < ξ := by
  obtain ⟨b,hb,g,_⟩ := h
  have h0 : 0 ≤ b := (norm_nonneg _).trans (g.1 0 (by simp) 0)
  have unit (x : Space) (hx : ‖x‖ ≤ 1) : ‖T x‖ ≤ b := by
    apply (BoundedContinuousFunction.norm_le h0).mpr
    intro i
    rw [ht]
    exact g.1 x (fun j => (x.norm_coe_le_norm j).trans hx) i
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ h0 ?_) hb
  intro x
  by_cases h : x = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have e := unit ((‖x‖:ℂ)⁻¹ • x) (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne'])
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn] at e
  rw [mul_comm b]
  exact (inv_mul_le_iff₀ hn).mp e

theorem at_cut (o : Old Ω) (i : ℕ) :
    ∃ c : Cut, i < c.m ∧ c.P = o.P ∧ c.U = o.U ∧ c.massAt = mass o.l o.p 0 := by
  obtain ⟨n,hn,c,e,hm,hp,hu⟩ := ((eventually_ge_atTop i).and o.cuts).exists
  refine ⟨c,?_,hp,hu,hm⟩
  rw [e]
  exact (Nat.lt_succ_of_le hn).trans_le (Nat.le_mul_of_pos_left _ o.hp)

def op (o : Old Ω) := model o.P o.U o.l o.p

theorem cut_entry (o : Old Ω) {c : Cut} (hp : c.P = o.P) (hu : c.U = o.U)
    (hm : c.massAt = mass o.l o.p 0) (hρ : 0 < ρ) (x : Space) (i : ℕ) :
    (c.basis hρ).step c.m x i = if i < c.m then op o x i else 0 := by
  rw [c.compression hρ hm,Cut.old,hp,hu];rfl

theorem bounded_op (o : Old Ω) : ∃ T : Op Space, Acts T (op o) := by
  obtain ⟨M,hM,h⟩ := old_bound o (one_pos : (0:ℝ) < 1)
  have bd (x : Space) (i : ℕ) : ‖op o x i‖ ≤ M*‖x‖ := by
    obtain ⟨c,hi,hp,hu,hm⟩ := at_cut o i
    have hn : ‖(c.basis (one_pos : (0:ℝ)<1)).step c.m‖ ≤ M := by
      simpa using (h c hp hu hm one_pos (le_refl c.m) 1).1
    have e := cut_entry o hp hu hm one_pos x i
    rw [ite_eq_left hi] at e
    rw [← e]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (((c.basis one_pos).step c.m).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  let A : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        exact congrFun (map_add (op o) (⇑x) (⇑y)) i
      map_smul' := by
        intro a x
        ext i
        exact congrFun (map_smul (op o) a (⇑x)) i }
  exact ⟨A.mkContinuous M (fun x => (BoundedContinuousFunction.norm_le
    (mul_nonneg hM.le (norm_nonneg _))).mpr (bd x)),fun _ => rfl⟩

def operator (o : Old Ω) : Op Space := Classical.choose (bounded_op o)
theorem represents (o : Old Ω) : Acts (operator o) (op o) := Classical.choose_spec (bounded_op o)

end Budget

end Block
end Krylov
end TQ.Bands
end
