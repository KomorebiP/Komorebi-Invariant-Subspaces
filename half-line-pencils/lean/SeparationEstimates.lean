module
public import LebesgueStages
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


/-- All subsequent comparisons can be paid from twice the present charge. -/
def reserve (j : ℕ) := 2 * θ (r.a j).state j

theorem reserve_pos (j : ℕ) : 0 < reserve r j :=
  mul_pos (by norm_num) (positive_charge j (r.a j).state.pos)

include p in
theorem reserve_step (j : ℕ) :
    θ (r.a j).state j + reserve r (j+1) ≤ reserve r j := by
  have h := (p j).margin.trans_le (min_le_left _ _)
  have e := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (1/4)^j by positivity)
  have f := mul_pos (show (0:ℝ) < (1/4)^j by positivity) (r.a j).state.pos
  unfold reserve θ charge
  rw [pow_succ]
  linarith

theorem reserve_small (j : ℕ) :
    2 * reserve r (j+1) ≤ rate (j+1) * (p j).μ / 4 := by
  have h := (p j).margin.trans_le (min_le_right _ _)
  have e := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) ≤ 1/2) (j+1)) h (r.a (j+1)).state.pos.le (by positivity)
  have h' := mul_pos (rate_pos (j+1)) (p j).positive
  unfold reserve θ charge rate
  unfold rate at h'
  linarith

theorem reserve_limit : Tendsto (reserve r) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul (2/256)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => (reserve_pos r j).le)
  intro j
  have e := mul_le_mul_of_nonneg_left (r.a j).state.cap (show (0:ℝ) ≤ (1/4)^j by positivity)
  change reserve r j ≤ 2/256 * (1/4)^j
  unfold reserve θ charge
  linarith

include p in
theorem family_later {i j : ℕ} (h : i ≤ j) :
    (r.a i).state.family ⊆ (r.a j).state.family := by
  induction j, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih => exact Finset.Subset.trans ih (family_grows r p j).1

theorem transport_step {i : ℕ} {q : ℂ[X]} (hq : q ∈ (r.a i).state.family)
    {A B : Op OneSpace} (hb : ‖B‖ ≤ (p i).selection.M)
    (hd : ‖A - B‖ ≤ (p i).selection.ξ) :
    ‖aeval A q - aeval B q‖ ≤ θ (r.a i).state i := by
  rcases subsingleton_or_nontrivial OneSpace with hs|hs
  · have e : A = B := by apply ContinuousLinearMap.ext;intro;exact Subsingleton.elim _ _
    rw [e,sub_self,norm_zero]
    exact (positive_charge i (r.a i).state.pos).le
  have he := (p i).selection.poly.1
  have h₁ := (p i).selection.poly.2.2.1
  have hm := (p i).selection.pos
  have c : Splitting.Control ((p i).selection.M+1) (p i).selection.ξ A B :=
    ⟨by linarith [norm_sub_norm_le A B],by linarith,by linarith [mul_nonneg hm.le he.le]⟩
  exact (c.poly he.le q).gap.trans ((p i).selection.poly.2.2.2.1 q hq).le

include p in
theorem transport_limit {A : ℕ → Op OneSpace} {T : Op OneSpace}
    (ht : Tendsto A atTop (𝓝 T))
    (step : ∀ i, ‖A i‖ ≤ (p i).selection.M ∧ ‖A (i+1) - A i‖ ≤ (p i).selection.ξ)
    {n : ℕ} {q : ℂ[X]} (hq : q ∈ (r.a n).state.family) :
    ‖aeval T q - aeval (A n) q‖ ≤ reserve r n := by
  have cp : Continuous (fun S : Op OneSpace => aeval S q) := by
    simp_rw [aeval_eq_sum_range]
    fun_prop
  have lim : Tendsto (fun j => aeval (A j) q) atTop (𝓝 (aeval T q)) :=
    cp.continuousAt.tendsto.comp ht
  apply le_of_tendsto (lim.sub_const (aeval (A n) q)).norm
  filter_upwards [eventually_ge_atTop n] with j hj
  suffices h : ‖aeval (A j) q - aeval (A n) q‖ + reserve r j ≤ reserve r n from
    (le_add_of_nonneg_right (reserve_pos r j).le).trans h
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have e := transport_step r p (family_later r p hj hq) (step j).1 (step j).2
    have tri := dist_triangle (aeval (A (j+1)) q) (aeval (A j) q) (aeval (A n) q)
    simp only [dist_eq_norm] at tri
    linarith [reserve_step r p j]

/-- The same shrinking bound holds for every polynomial already selected
at the given level, even if the polynomial depends on the level. -/
theorem direct_transport {T : Op OneSpace} (ht : Tendsto (direct r p) atTop (𝓝 T))
    {n : ℕ} {q : ℂ[X]} (hq : q ∈ (r.a n).state.family) :
    ‖aeval T q - aeval (direct r p n) q‖ ≤ reserve r n :=
  transport_limit r p ht (fun i => ⟨(tight_powers r p i).1,tight_direct_step r p i⟩) hq

theorem reverse_transport {T : Op OneSpace} (ht : Tendsto (reverseOp r p) atTop (𝓝 T))
    {n : ℕ} {q : ℂ[X]} (hq : q ∈ (r.a n).state.family) :
    ‖aeval T q - aeval (reverseOp r p n) q‖ ≤ reserve r n :=
  transport_limit r p ht (fun i => ⟨(tight_powers r p i).2.1,tight_reverse_step r p i⟩) hq

end Budget.Cells

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

theorem advance_commute (n j : ℕ) (A : Op Space) :
    Commute (advance r p n A) (project (p n).link.d j) := by
  let P := project (p n).link.d j
  have e : chop (widthAt r p (n+1)) * P = P * chop (widthAt r p (n+1)) := by
    ext x i
    unfold P
    rw [mul_apply_eq_comp,mul_apply_eq_comp,chop_at,project_at,project_at,chop_at]
    split_ifs <;> rfl
  change advance r p n A * P = P * advance r p n A
  rw [advance,mul_assoc,(repeat_commute _ _ _).eq,← mul_assoc,e,mul_assoc]

theorem flip_project (k j : ℕ) {A : Op Space} (h : Commute A (project d j)) :
    flip k (project d j * A) = project d j * flip k A := by
  ext x i
  rw [← h.eq,mul_apply_eq_comp,project_at,flip_eval,flip_eval]
  have he : project d j (atom i) = if i/d = j then atom i else 0 := by
    ext l
    rw [project_at]
    by_cases hl : l = i
    · subst l;split <;> rfl
    · have z : atom i l = 0 := ite_eq_right hl
      split_ifs <;> simp [z]
  split_ifs <;> simp_all

theorem flip_scale (k : ℕ) (A : Op Space) (z : ℂ) :
    flip k (z • A) = z • flip k A := by
  ext x j
  simp only [flip_eval,smul_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  split <;> simp [Finset.mul_sum,mul_assoc]

def signProjection (n : ℕ) := project (p n).link.d (p n).link.H - project (p n).link.d 0

theorem sign_bound (n : ℕ) : ‖signProjection r p n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  have h := (p n).height
  rw [signProjection,sub_apply,BoundedContinuousFunction.sub_apply,project_at,project_at]
  split_ifs <;> first | omega | simp [x.norm_coe_le_norm]

theorem signed_dual (n : ℕ) :
    signProjection r p n * advance r p n (dualCut r p n) =
      flip (widthAt r p (n+1)) (signProjection r p n * advance r p n (p n).a) := by
  rw [full_dual,signProjection,sub_mul,sub_mul,← flip_sub,
    flip_project _ _ (advance_commute r p n _ _),flip_project _ _ (advance_commute r p n _ _)]

theorem dual_power_gap (n : ℕ) :
    ‖(p n).scale • dualCut r p (n+1) ^ (p n).link.d -
      signProjection r p n * advance r p n (dualCut r p n)‖ ≤ (p n).selection.ξ := by
  have hd := (p n).link.c.pos.trans (p n).link.step.data.larger
  rw [signed_dual,dualCut,flip_power (acts_inside r p (n+1)) hd,← flip_scale,flip_sub]
  apply flip_norm (p n).selection.poly.1.le
  intro j
  obtain ⟨b,hb,_,hc⟩ := (p n).link.bounds.2.1
  have he := (((represents (r.a (n+1)).state.o).pow (p n).link.d).scale (p n).scale).sub
    (signed_acts (p n).height (p n).a (d := (p n).link.d))
  refine le_trans ?_ ((hc.2 j (widthAt r p (n+1))).trans hb.le)
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hp : ((p (n+1)).a ^ (p n).link.d) (atom j) i =
      (operator (r.a (n+1)).state.o ^ (p n).link.d) (atom j) i :=
    (cut_pow (p (n+1)).link.oldP (p (n+1)).link.oldU (p (n+1)).link.masses
      (p (n+1)).link.hρ hd (atom j) i).trans (ite_eq_left hi')
  have hs : (signProjection r p n * advance r p n (p n).a) (atom j) i =
      signedOp (p n).link.d (p n).link.H (p n).a (atom j) i := by
    simp only [signProjection,signedOp,advance,mul_apply_eq_comp,sub_apply,
      BoundedContinuousFunction.sub_apply,project_at,chop_at,ite_eq_left hi']
  rw [sub_apply,BoundedContinuousFunction.sub_apply,smul_apply,
    BoundedContinuousFunction.smul_apply,hp,hs]
  exact le_of_eq (congrArg norm (congrFun (he (atom j)) i))


local instance : NormOneClass (Op Space) where
  norm_one := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [one_mul];exact le_rfl)
    · have h := ((1 : Op Space).le_opNorm (atom 0)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _))
      have e := (atom 0).norm_coe_le_norm 0
      change ‖spike 0 0‖ ≤ ‖atom 0‖ at e
      simp only [spike,ite_true,norm_one] at e
      exact e.trans h


theorem dual_split (n : ℕ) {f g : ℂ[X]} (hf : f ∈ (r.a n).state.family)
    (hg : g ∈ (r.a n).state.family) :
    let v := p n
    let B := advance r p n (dualCut r p n)
    ‖aeval (dualCut r p (n+1)) (Splitting.test (root f) (root g) v.link.d v.scale) -
      (project v.link.d 0 * aeval B f + project v.link.d v.link.H * aeval B g)‖ < θ (r.a n).state n := by
  intro v B
  have ha : ‖B‖ ≤ v.selection.M :=
    (advance_norm r p n _).trans (v.selection.common v.link.c v.link.oldP v.link.oldU
      v.link.masses v.link.hρ le_rfl).2.1
  have hb : ‖signProjection r p n * B‖ ≤ v.selection.M :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (sign_bound r p n)).trans ha)
  have h := Splitting.split (root f) (root g) (positive_charge n (r.a n).state.pos)
    (dualCut r p (n+1)) B (project v.link.d 0) (project v.link.d v.link.H)
    (advance_commute r p n _ _) (advance_commute r p n _ _)
    (by rw [project_mul,ite_eq_left rfl]) (by rw [project_mul,ite_eq_left rfl])
    (by rw [project_mul,ite_eq_right v.height.ne]) (by rw [project_mul,ite_eq_right v.height.ne'])
    v.link.d v.scale ha hb v.selection.poly.1
    v.selection.poly.2.2.1 (v.selection.poly.2.2.2.2 f hf g hg)
    (tight_adjacent_dual r p n) (dual_power_gap r p n)
  rw [times_root ((r.a n).state.dvd f hf),times_root ((r.a n).state.dvd g hg)] at h
  exact h

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
