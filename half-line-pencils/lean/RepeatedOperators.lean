module
public import CompressedPowers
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

theorem part_bound (x : Space) (d j : ℕ) : ‖chunk d x j‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro k
  rw [chunk_at]
  split
  · exact x.norm_coe_le_norm _
  · rw [norm_zero];exact norm_nonneg _

def repeatOp (d : ℕ) (a : Op Space) : Op Space :=
  let T := asSeq d (repeated a)
  let bd (x : Space) (i : ℕ) : ‖T x i‖ ≤ ‖a‖*‖x‖ :=
    ((a (chunk d x (i/d))).norm_coe_le_norm (i%d)).trans
      ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (part_bound x d _) (norm_nonneg _)))
  let B : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        exact congrFun (map_add T (⇑x) (⇑y)) i
      map_smul' := by
        intro z x
        ext i
        exact congrFun (map_smul T z (⇑x)) i }
  B.mkContinuous ‖a‖ (fun x => (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (bd x))

theorem repeat_acts (a : Op Space) (d : ℕ) : Acts (repeatOp d a) (asSeq d (repeated a)) :=
  fun _ => rfl

theorem repeat_norm (a : Op Space) (d : ℕ) : ‖repeatOp d a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro i
  exact ((a (chunk d x (i/d))).norm_coe_le_norm (i%d)).trans
    ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (part_bound x d _) (norm_nonneg _)))

theorem repeat_at (a : Op Space) (d : ℕ) (x : Space) (i : ℕ) :
    repeatOp d a x i = a (chunk d x (i/d)) (i%d) := rfl

theorem repeat_pow {a : Op Space} (hd : 0 < d) (ha : ∀ x, Inside d (a x)) (k : ℕ) :
    repeatOp d a ^ k = repeatOp d (a^k) := by
  have h : ∀ x, Supported d x → Supported d (repeated a x) := fun _ _ _ => ha _
  have e (x : Blocks) (j n : ℕ) : (repeated a ^ n) x j = (a^n) (x j) := by
    induction n with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,mul_apply_eq_comp]
      exact congrArg a ih
  ext x i
  rw [(repeat_acts a d).pow k x,asSeq_pow hd h]
  exact congrArg (fun z : Space => z (i%d)) (e (chunk d x) (i/d) k)

theorem repeat_cut {o : Old Ω} {c : Cut} (hp : c.P = o.P) (hu : c.U = o.U)
    (hm : c.massAt = mass o.l o.p 0) (hρ : 0 < ρ) (hd : c.m ≤ d) (k : ℕ) :
    ‖repeatOp d ((c.basis hρ).step c.m) ^ k‖ ≤ ‖operator o ^ k‖ := by
  have hi (x : Space) : Inside d ((c.basis hρ).step c.m x) :=
    fun i hi => step_inside c hρ le_rfl x i (hd.trans hi)
  rw [repeat_pow (c.pos.trans_le hd) hi]
  exact (repeat_norm _ _).trans (norm_cut_pow hp hu hm hρ _)

def project (d j : ℕ) : Op Space :=
  let bd (x : Space) (i : ℕ) : ‖if i/d = j then x i else 0‖ ≤ ‖x‖ := by
    split
    · exact x.norm_coe_le_norm _
    · rw [norm_zero];exact norm_nonneg _
  let P : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        change (if i/d = j then x i + y i else 0) =
          (if i/d = j then x i else 0) + (if i/d = j then y i else 0)
        split <;> simp
      map_smul' := by
        intro z x
        ext i
        change (if i/d = j then z*x i else 0) = z * (if i/d = j then x i else 0)
        split <;> simp }
  P.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (bd x))

theorem project_at (d j : ℕ) (x : Space) (i : ℕ) :
    project d j x i = if i/d = j then x i else 0 := rfl

end Budget

end Block
end Krylov
end TQ.Bands
end
