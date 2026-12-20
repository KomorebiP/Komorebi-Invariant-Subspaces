module
public import PhysicalBasis
public import OrbitSchedule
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


def continuousRows (U : Rows) : Op Space :=
  let bd (x : Space) (i : ℕ) : ‖extract U i x‖ ≤ U.cap*‖x‖ :=
    ((extract U i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (extract_norm _ _) (norm_nonneg _))
  let A : Space →ₗ[ℂ] Space :=
    { toFun := fun x => embed _ _ (bd x)
      map_add' := by
        intro x y
        ext i
        exact map_add (extract U i) _ _
      map_smul' := by
        intro a x
        ext i
        exact map_smul (extract U i) _ _ }
  A.mkContinuous U.cap (fun x => (BoundedContinuousFunction.norm_le
    (mul_nonneg U.pos.le (norm_nonneg _))).mpr (bd x))

theorem continuousRows_eval (U : Rows) (x : Space) :
    ⇑(continuousRows U x) = U.linear x :=
  funext fun i => extract_eval U i x

theorem continuousRows_column (P U : Rows) (hu : U.linear * P.linear = 1) (j : ℕ) :
    continuousRows U (columnVec P j) = columnVec ident j := by
  ext i
  exact inverse_eval P U hu i j

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

def frontRows (hC : 1 ≤ C) := rowsOf (c.pos.trans P.data.larger) (local_make P)
  (mul_pos (one_pos.trans_le hC) (mul_pos (fee_pos _ _) one_pos)) (schur_make P hC)

def backRows (hC : 1 ≤ C) := rowsOf (c.pos.trans P.data.larger) (local_read P)
  (mul_pos (fee_pos _ _) (mul_pos (one_pos.trans_le hC) one_pos)) (schur_read P hC)

variable (hC : 1 ≤ C)

theorem front_linear : (frontRows P hC).linear = asSeq d (make P) :=
  rowsOf_linear _ _ _ _

theorem back_linear : (backRows P hC).linear = asSeq d (readBack P) :=
  rowsOf_linear _ _ _ _

theorem undo_rows : (backRows P hC).linear * (frontRows P hC).linear = 1 := by
  rw [front_linear,back_linear,undo]

theorem redo_rows : (frontRows P hC).linear * (backRows P hC).linear = 1 := by
  rw [front_linear,back_linear,redo]

theorem admissible_cut (l : ℕ → ℝ) (hl : ∀ i, 0 < l i) (n : ℕ) (hn : H ≤ n) :
    ∃ K : Cut, K.m = d*(n+1) ∧ K.massAt = mass l d 0 ∧
      K.P = frontRows P hC ∧ K.U = backRows P hC := by
  have hd := c.pos.trans P.data.larger
  rw [Nat.mul_comm]
  refine ⟨⟨(n+1)*d,by positivity,frontRows P hC,backRows P hC,undo_rows P hC,redo_rows P hC,
    ?_,?_,?_,mass l d 0,pre_pos hl d 0⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi k hk
    exact (local_make P).cross hd (by omega : H < n+1) (i := i) (j := k) (by omega)
  · intro i hi k hk
    exact (local_make P).cross hd (by omega : H < n+1) (i := k) (j := i) (by omega)
  · intro i hi k hk
    exact (local_read P).cross hd (by omega : H < n+1) (i := i) (j := k) (by omega)

/-- Return the conjugated model in the input type of the next step.
Its functional pulls the orbit-coordinate row through the full inverse. -/
def nextModel (hC : 1 ≤ C) (hη : 0 < η) : Old Ω :=
  let O := P.data.data.next (xi_graded (order_kernel (bounded_order _ _)) N)
    P.data.degree hη hρ
  { u := O.u
    P := frontRows P hC
    U := backRows P hC
    p := d
    hp := c.pos.trans P.data.larger
    l := O.l
    pos := O.pos
    zero := O.zero
    ψ := O.ψ.comp (continuousRows (backRows P hC))
    coeff := by
      intro i
      rw [ContinuousLinearMap.comp_apply,map_smul,
        continuousRows_column _ _ (undo_rows P hC)]
      exact O.coeff i
    cuts := (eventually_ge_atTop H).mono fun n hn => admissible_cut P hC O.l O.pos n hn }

end Block
end Krylov
end TQ.Bands
end
