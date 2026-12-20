module
public import AssociateCuts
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
variable {X : Exact E} {Y : Exact F} {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ}

variable {S : Duo}
open scoped ENNReal

variable {f : Functions X} {φ : E →L[ℂ] ℂ} {y : ℝ → ℂ}


theorem eval_paste (P Q : Mask) (S T : Duo) (x : E) (φ : E →L[ℂ] ℂ) (a b : ℂ) :
    φ (X.lift (paste P Q S T a b) x) =
      a * φ (X.lift Q.pair (X.lift S (X.lift P.pair x))) +
      b * (φ - φ.comp (X.lift Q.pair)) (X.lift T (x-X.lift P.pair x)) := by
  simp only [paste,Mask.rest,X.lift_plus,X.lift_scale,X.lift_times,X.lift_diff,
    X.lift_unit,mul_apply_eq_comp,add_apply,smul_apply,sub_apply,
    show ∀ z : E, (1 : Op E) z = z from fun _ => rfl,
    map_add,map_smul,map_sub,smul_eq_mul,ContinuousLinearMap.comp_apply]

theorem Density.truncations (h : Density f φ y) (x : E) (C : ℝ) :
    Pairing.Truncations (tests X (evaluation E) C) φ x (partRow h)
      (fun j => X.lift (f.window x j).pair x) := by
  constructor
  · refine ⟨‖φ‖*(C*‖x‖),?_⟩
    rintro _ ⟨g,⟨T,ht,e⟩,rfl⟩
    change ‖g φ x‖ ≤ _
    rw [e]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((X.lift T).le_opNorm x).trans (mul_le_mul_of_nonneg_right (X.bound T ht) (norm_nonneg _)))
      (norm_nonneg _))
  · rintro g ⟨T,_,e⟩
    simp only [e]
    exact part_lim h _
  · rintro g ⟨T,_,e⟩ i
    obtain ⟨a,ha⟩ := part_read h i
    simp only [e]
    change Tendsto (fun j => partRow h i (X.lift T (X.lift (f.window x j).pair x)))
      atTop (𝓝 (partRow h i (X.lift T x)))
    simp only [ha,X.read_lift,Duo.act_eval]
    simpa only [X.read_lift,Duo.act_eval] using f.read_limit x (T.swap.coreMap a)
  · rintro i j g ⟨T,ht,e⟩ k ⟨R,hr,l⟩ a b ha hb
    let W := paste (f.window x j) (slice h i) T R a b
    refine ⟨testOf X (evaluation E) W,⟨W,paste_cost _ _ ht hr ha hb,fun _ _ => rfl⟩,?_⟩
    rw [e,l]
    exact eval_paste (X := X) (f.window x j) (slice h i) T R x φ a b

theorem local_convergence {G : Set (E →ₗ[ℂ] F →ₗ[ℂ] ℂ)} {x : E} {y : F}
    {u : ℕ → E} {v : ℕ → F} (d : Pairing.Truncations G x y u v)
    {g : ℕ → E →ₗ[ℂ] F →ₗ[ℂ] ℂ} (hg : ∀ n, g n ∈ G)
    (hu : ∀ i, Tendsto (fun n => g n (u i) y) atTop (𝓝 0))
    (hv : ∀ j, ∀ i, Tendsto (fun n => g n (x-u i) (v j)) atTop (𝓝 0)) :
    Tendsto (fun n => g n x y) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨i,j,h⟩ := d.tails hp
  filter_upwards [Metric.tendsto_nhds.mp (hu i) _ hp,
    Metric.tendsto_nhds.mp (hv j i) _ hp] with n h₁ h₂
  simp only [dist_zero_right] at h₁ h₂ ⊢
  have ht := h _ (hg n)
  have eq : g n x y = g n (u i) y + g n (x-u i) (v j) + g n (x-u i) (y-v j) := by
    simp only [map_sub,LinearMap.sub_apply]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans_lt (by linarith [norm_add_le (g n (u i) y) (g n (x-u i) (v j))])


theorem Density.convergence (d : Density f φ y) {T : ℕ → Duo}
    (ht : ∀ n, (T n).Bound C) (hz : Vanishes T)
    (hS : BuiltPair S.A S.B) (x : E) :
    Tendsto (fun n => φ (X.lift (T n) x)) atTop (𝓝 0) := by
  refine local_convergence (d.truncations x C) (g := fun n => testOf X (evaluation E) (T n))
    (fun n => ⟨_,ht n,fun _ _ => rfl⟩) ?_ ?_
  · intro i
    obtain ⟨a,ha⟩ := part_read d i
    change Tendsto (fun n => partRow d i (X.lift (T n) x)) atTop (𝓝 0)
    simp only [ha,X.read_lift,Duo.act_eval]
    exact hz.swap.common (X.sum x) _
  · intro j i
    obtain ⟨a,ha⟩ := f.truncated x j
    obtain ⟨b,hb⟩ := part_read d i
    change Tendsto (fun n => (φ - partRow d i) (X.lift (T n) (X.lift (f.window x j).pair x)))
      atTop (𝓝 0)
    rw [ha]
    have u : Tendsto (fun n => φ (X.lift (T n) (X.inc a))) atTop (𝓝 0) := by
      simp only [X.lift_inc]
      exact hz.common (d.asSum hS) a
    have v : Tendsto (fun n => partRow d i (X.lift (T n) (X.inc a))) atTop (𝓝 0) := by
      simp only [hb,X.read_lift,Duo.act_eval]
      exact hz.swap.common (X.sum _) _
    simpa only [sub_apply,sub_zero] using u.sub v

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
