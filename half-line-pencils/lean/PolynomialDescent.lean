module
public import RetainedSlots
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

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def partOp (n j : ℕ) (q : ℂ[X]) :=
  project (p n).link.d j * aeval (advance r p n (dualCut r p n)) q

theorem dual_local (n : ℕ) {q : ℂ[X]} (hq : X^2 ∣ q) (x : Space) :
    aeval (dualCut r p n) q (chop (widthAt r p n) x) = aeval (dualCut r p n) q x ∧
    Inside (widthAt r p n) (aeval (dualCut r p n) q x) := by
  obtain ⟨f,rfl⟩ := hq
  have e : dualCut r p n (chop (widthAt r p n) x) = dualCut r p n x :=
    dual_depends r p n (fun i hi => by rw [chop_at,ite_eq_left hi])
  constructor
  · rw [sq,mul_comm (X*X) f,← mul_assoc,map_mul,aeval_X,mul_apply_eq_comp,mul_apply_eq_comp,e]
  · rw [sq,mul_assoc,map_mul,aeval_X,mul_apply_eq_comp]
    exact dual_inside r p n _

theorem parts_join (n : ℕ) {f g : ℂ[X]} (hf : X^2 ∣ f) (hg : X^2 ∣ g) (w : Space) :
    Joined r p n (aeval (dualCut r p n) f (child r p n 0 w))
      (aeval (dualCut r p n) g (child r p n (p n).link.H w))
      ((partOp r p n 0 f + partOp r p n (p n).link.H g) w) := by
  let d := (p n).link.d
  let H := (p n).link.H
  have hd : widthAt r p n < d := (p n).link.step.data.larger
  have hh : 0 < H := (p n).height
  have ho := offset_le r p n
  have e (j k : ℕ) {q : ℂ[X]} (hq : X^2 ∣ q) (i : ℕ) (hi : i < d)
      (hm : j*d+i < widthAt r p (n+1)) :
      partOp r p n k q w (j*d+i) =
        if j = k then aeval (dualCut r p n) q (child r p n j w) i else 0 := by
    rw [partOp,mul_apply_eq_comp,project_at,advance_poly r p n (dual_inside r p n) hq,
      advance,mul_apply_eq_comp,chop_at,ite_eq_left hm,repeat_at]
    have he : (j*d+i)%d = i := by rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
    unfold d at hi hm he ⊢
    rw [position j hi,he,child,(dual_local r p n hq _).1]
  have ex (j i : ℕ) (hi : i < d) (hm : j*d+i < widthAt r p (n+1)) :
      (partOp r p n 0 f + partOp r p n H g) w (j*d+i) =
      (if j = 0 then aeval (dualCut r p n) f (child r p n j w) i else 0) +
        (if j = H then aeval (dualCut r p n) g (child r p n j w) i else 0) := by
    rw [add_apply,BoundedContinuousFunction.add_apply,e j 0 hf i hi hm,e j H hg i hi hm]
  change widthAt r p n ≤ H*d ∧ H*d+widthAt r p n ≤ widthAt r p (n+1) at ho
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he := ex 0 i (hi.trans hd) (by rw [zero_mul]; omega)
    rw [zero_mul,zero_add,ite_eq_left rfl,ite_eq_right hh.ne,add_zero] at he
    exact he
  · intro i hi
    have he := ex H i (hi.trans hd) (by omega)
    rw [ite_eq_right hh.ne',ite_eq_left rfl,zero_add] at he
    exact he
  intro i hi
  by_cases hm : i < widthAt r p (n+1)
  · have he := ex (i/d) (i%d) (Nat.mod_lt _ ((p n).link.c.pos.trans hd))
      (by rw [Nat.mul_comm,Nat.div_add_mod];exact hm)
    have eq : i/d*d+i%d = i := by rw [Nat.mul_comm,Nat.div_add_mod]
    rw [eq] at he
    rw [he]
    simp only [kept,Finset.mem_union,Finset.mem_range,Finset.mem_image] at hi
    have z {q : ℂ[X]} (hq : X^2 ∣ q) (j : ℕ) (hj : j = 0 ∨ j = H) :
        (if i/d = j then aeval (dualCut r p n) q (child r p n (i/d) w) (i%d) else 0) = 0 := by
      split
      next ej =>
        apply (dual_local r p n hq _).2
        apply not_lt.mp
        intro lt
        rw [ej] at eq
        rcases hj with rfl|rfl
        · rw [zero_mul,zero_add] at eq; exact hi (.inl (eq ▸ lt))
        · exact hi (.inr ⟨_,lt,eq⟩)
      · rfl
    rw [z hf 0 (.inl rfl),z hg H (.inr rfl),zero_add]
  · simp only [partOp,add_apply,BoundedContinuousFunction.add_apply,mul_apply_eq_comp,project_at,
      advance_poly r p n (dual_inside r p n) hf,advance_poly r p n (dual_inside r p n) hg]
    simp only [advance,mul_apply_eq_comp,chop_at,ite_eq_right hm,ite_self,zero_add]

theorem parts_norm (n : ℕ) {f g : ℂ[X]} (hf : X^2 ∣ f) (hg : X^2 ∣ g)
    (le : ‖aeval (dualCut r p n) f‖ ≤ C) (le' : ‖aeval (dualCut r p n) g‖ ≤ C) :
    ‖partOp r p n 0 f + partOp r p n (p n).link.H g‖ ≤ C := by
  have hc := (norm_nonneg _).trans le
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  have h {q : ℂ[X]} (hq : X^2 ∣ q) (he : ‖aeval (dualCut r p n) q‖ ≤ C) (i : ℕ) :
      ‖aeval (advance r p n (dualCut r p n)) q w i‖ ≤ C*‖w‖ := by
    rw [advance_poly r p n (dual_inside r p n) hq]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (((advance r p n _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((advance_norm r p n _).trans he) (norm_nonneg _)))
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  have hh := (p n).height
  simp only [partOp,add_apply,BoundedContinuousFunction.add_apply,mul_apply_eq_comp,project_at]
  split_ifs <;> first | omega | simpa using h hf le i | simpa using h hg le' i | simp;positivity

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def gain (n : ℕ) (v w : Space) (M a : ℝ) :=
  ∃ q ∈ (r.a n).state.family, ‖aeval (dualCut r p n) q‖ ≤ M ∧
    a ≤ pay r p n v (aeval (dualCut r p n) q w)

theorem combine (n : ℕ) {v w : Space} {a b : ℝ} (hw : ‖w‖ ≤ 1)
    (ha : gain r p n (child r p n 0 v) (child r p n 0 w) M a)
    (hb : gain r p n (child r p n (p n).link.H v) (child r p n (p n).link.H w) M b) :
    gain r p (n+1) v w (M + θ (r.a n).state n)
      ((a+b)/2 - θ (r.a n).state n * massAtLevel r p (n+1) v) := by
  obtain ⟨f,hf,ef,af⟩ := ha
  obtain ⟨g,hg,eg,ag⟩ := hb
  have df := (r.a n).state.dvd _ hf
  have dg := (r.a n).state.dvd _ hg
  let U := partOp r p n 0 f + partOp r p n (p n).link.H g
  let q := Splitting.test (root f) (root g) (p n).link.d (p n).scale
  let S := aeval (dualCut r p (n+1)) q
  have h : ‖S-U‖ ≤ θ (r.a n).state n := (dual_split r p n hf hg).le
  have hu : ‖U‖ ≤ M := parts_norm r p n df dg ef eg
  refine ⟨q,(family_grows r p n).2.2 _ hf _ hg,?_,?_⟩
  · change ‖S‖ ≤ _
    linarith [norm_sub_norm_le S U]
  have he := pay_gap r p (n+1) v w h hw
  have avg := Joined.average r p (parts_join r p n df dg w) v
  change pay r p (n+1) v (U w) = _ at avg
  rw [avg] at he
  change _ ≤ pay r p (n+1) v (S w)
  linarith

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
