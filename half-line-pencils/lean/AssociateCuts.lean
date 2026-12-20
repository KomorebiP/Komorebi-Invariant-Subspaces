module
public import AssociateSum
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


theorem Functions.core_product (f : Functions X) (x : E) (a : Core) :
    Integrable (fun t => f.val x t * vec a t) half := by
  have good (b : Core) (hb : X.read x b ≠ 0) :
      Integrable (fun t => f.val x t * vec b t) half := by
    rw [f.test] at hb
    have k : Integrable (fun t => vec b t * f.val x t) half :=
      Classical.byContradiction fun he => hb (integral_undef he)
    exact k.congr (Eventually.of_forall fun _ => mul_comm _ _)
  by_cases hs : X.read x a = 0
  · by_cases hz : X.read x = 0
    · have hx := X.inj (hz.trans (map_zero _).symm)
      have h : f.val x =ᵐ[half] 0 := by
        rw [hx,← map_zero X.inc]
        apply (f.inc 0).trans
        rw [map_zero]
        exact Lp.coeFn_zero _ _ _
      exact (integrable_zero _ _ _).congr (by filter_upwards [h] with t ht; simp [ht])
    obtain ⟨b,hb⟩ : ∃ b, X.read x b ≠ 0 := by
      by_contra! he
      exact hz (LinearMap.ext he)
    have ha := good (a+b) (by rw [map_add,hs,zero_add];exact hb)
    apply (ha.sub (good b hb)).congr
    filter_upwards [Lp.coeFn_add (vec a) (vec b)] with t ht
    rw [Pi.sub_apply,show vec (a+b) = vec a + vec b from rfl,ht,Pi.add_apply,mul_add,add_sub_cancel_right]
  exact good a hs

theorem Functions.read_limit (f : Functions X) (x : E) (a : Core) :
    Tendsto (fun n => X.read (X.lift (f.window x n).pair x) a) atTop (𝓝 (X.read x a)) := by
  have eq (z : E) : X.read z a = ∫ t, f.val z t * vec a t ∂half :=
    (f.test z a).trans (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))
  rw [eq]
  apply (windows_limit (f.meas x) (f.core_product x a)).congr
  intro n
  rw [eq]
  apply integral_congr_ae
  filter_upwards [f.restrict (windows_meas (f.meas x) n) x] with t ht
  exact congrArg (· * vec a t) ht.symm

def slice (d : Density f φ y) (n : ℕ) := spatialMask (windows_meas d.meas n)

def partRow (d : Density f φ y) (n : ℕ) := φ.comp (X.lift (slice d n).pair)

theorem part_eval (d : Density f φ y) (n : ℕ) (x : E) :
    partRow d n x = ∫ t, (windows y n).indicator y t * f.val x t ∂half := by
  apply (d.eval _).trans
  apply integral_congr_ae
  filter_upwards [f.restrict (windows_meas d.meas n) x] with t ht
  change f.val (X.lift (slice d n).pair x) t = _ at ht
  change f.val (X.lift (slice d n).pair x) t * y t = _
  rw [ht]
  by_cases h : t ∈ windows y n <;> simp [h,mul_comm]

theorem part_read (d : Density f φ y) (n : ℕ) :
    ∃ a : Core, ∀ x, partRow d n x = X.read x a := by
  obtain ⟨a,ha⟩ := windows_core d.meas n
  refine ⟨a,fun x => ?_⟩
  rw [part_eval,f.test]
  apply integral_congr_ae
  filter_upwards [ha] with t ht
  rw [ht]

theorem part_lim (d : Density f φ y) (x : E) :
    Tendsto (fun n => partRow d n x) atTop (𝓝 (φ x)) := by
  rw [d.eval]
  have h := windows_limit d.meas
    (show Integrable (fun t => y t * f.val x t) half from
      (d.product x).congr (Eventually.of_forall fun _ => mul_comm _ _))
  simp_rw [part_eval]
  rw [integral_congr_ae (show (fun t => f.val x t * y t) =ᵐ[half] fun t => y t * f.val x t from
    Eventually.of_forall fun _ => mul_comm _ _)]
  exact h

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
