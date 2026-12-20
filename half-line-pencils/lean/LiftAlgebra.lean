module
public import ExactSpaces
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


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Exact
variable (X : Exact E)

theorem lift_plus (S T : Duo) : X.lift (S.plus T) = X.lift S + X.lift T := by
  apply ContinuousLinearMap.ext
  intro x
  apply X.inj
  rw [add_apply,map_add,read_lift,read_lift,read_lift]
  apply LinearMap.ext
  intro a
  rw [LinearMap.add_apply,Duo.act_eval,Duo.act_eval,Duo.act_eval]
  have eq : (S.plus T).swap.coreMap a = S.swap.coreMap a + T.swap.coreMap a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ContinuousLinearMap.ext fun y => map_add (form a) (S.A y) (T.A y)
  rw [eq,map_add]

theorem lift_scale (S : Duo) (c : ℂ) : X.lift (S.scale c) = c • X.lift S := by
  apply ContinuousLinearMap.ext
  intro x
  apply X.inj
  rw [smul_apply,map_smul,read_lift,read_lift]
  apply LinearMap.ext
  intro a
  rw [LinearMap.smul_apply,Duo.act_eval,Duo.act_eval]
  have eq : (S.scale c).swap.coreMap a = c • S.swap.coreMap a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ContinuousLinearMap.ext fun y => map_smul (form a) c (S.A y)
  rw [eq,map_smul]

theorem lift_nil : X.lift Duo.nil = 0 := by
  have h : Duo.nil = Duo.unit.scale 0 := by
    unfold Duo.nil Duo.scale
    simp
  rw [h,lift_scale,zero_smul]

theorem lift_diff (S T : Duo) : X.lift (S.diff T) = X.lift S - X.lift T := by
  rw [Duo.diff,lift_plus,lift_scale,neg_one_smul,sub_eq_add_neg]

theorem lift_gap (S T : Duo) (ha : ‖S.A-T.A‖ ≤ C) (hb : ‖S.B-T.B‖ ≤ C) :
    ‖X.lift S - X.lift T‖ ≤ C := by
  rw [← lift_diff]
  apply X.bound
  rw [Duo.Bound,Duo.diff_A,Duo.diff_B]
  exact ⟨ha,hb⟩

end Exact

namespace Duo

def power (S : Duo) : ℕ → Duo := Nat.rec unit (fun _ D => D.times S)

theorem power_next (S : Duo) (n : ℕ) : S.power (n+1) = (S.power n).times S := rfl

theorem power_A (S : Duo) (n : ℕ) : (S.power n).A = S.A ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change (S.power n).A * S.A = _
    rw [ih,pow_succ]

theorem power_B (S : Duo) (n : ℕ) : (S.power n).B = S.B ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change S.B * (S.power n).B = _
    rw [ih,pow_succ']

theorem lift_power (S : Duo) (X : Exact E) (n : ℕ) :
    X.lift (S.power n) = X.lift S ^ n := by
  induction n with
  | zero => rw [pow_zero,show S.power 0 = unit from rfl,X.lift_unit]
  | succ n ih => rw [power_next,X.lift_times,ih,pow_succ]

def total (f : ℕ → Duo) : ℕ → Duo := Nat.rec nil (fun i D => D.plus (f i))

theorem total_next (f : ℕ → Duo) (n : ℕ) : total f (n+1) = (total f n).plus (f n) := rfl

def poly (S : Duo) (q : ℂ[X]) : Duo :=
  total (fun i => (S.power i).scale (q.coeff i)) (q.natDegree+1)

theorem poly_A (S : Duo) (q : ℂ[X]) : (S.poly q).A = aeval S.A q := by
  rw [poly,aeval_eq_sum_range]
  generalize q.natDegree+1 = n
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    rw [total_next,Finset.sum_range_succ]
    exact congrArg₂ (· + ·) ih (congrArg (q.coeff n • ·) (power_A S n))

theorem poly_B (S : Duo) (q : ℂ[X]) : (S.poly q).B = aeval S.B q := by
  rw [poly,aeval_eq_sum_range]
  generalize q.natDegree+1 = n
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    rw [total_next,Finset.sum_range_succ]
    exact congrArg₂ (· + ·) ih (congrArg (q.coeff n • ·) (power_B S n))

theorem lift_poly (S : Duo) (X : Exact E) (q : ℂ[X]) :
    X.lift (S.poly q) = aeval (X.lift S) q := by
  rw [poly,aeval_eq_sum_range]
  generalize q.natDegree+1 = n
  induction n with
  | zero => rw [Finset.sum_range_zero];exact X.lift_nil
  | succ n ih =>
    rw [total_next,X.lift_plus,X.lift_scale,lift_power,ih,Finset.sum_range_succ]

end Duo
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
