module
public import PhysicalRun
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


/-- A common finite bound on the nonzero entries in each column
suffices to transpose the row representation. -/
def transposeOf (U : Rows) (w : ℕ → ℕ) (hw : ∀ i j, w i ≤ j → U.A j i = 0) : Rows where
  A i j := U.A j i
  cap := U.cap
  pos := U.pos
  width := w
  finite := hw
  rows n i := U.cols n i
  cols n j := U.rows n j

def revRows {T : Module.End ℂ Blocks} {b : ℝ} (hd : 0 < d) (h : Local H T) (hb : 0 < b)
    (s : Schur (asSeq d T) b) : Rows :=
  transposeOf (rowsOf hd h hb s) (width d H) fun i j hj => by
    have e := width_gt hd H i
    unfold width at e hj
    exact h.cross hd (by omega : H < i+H+1) (i := j) (j := i) (by omega)

def Rev (U V : Rows) := ∀ i j, V.A i j = U.A j i

theorem on_spikes (U V R : Rows)
    (h : ∀ i j, (U.linear * V.linear) (spike j) i = R.A i j) :
    U.linear * V.linear = R.linear := by
  ext x i
  let n := max (R.width i) ((Finset.range (U.width i)).sup V.width)
  let z : Seq := ∑ j ∈ Finset.range n, x j • spike j
  have e (j) (hj : j < n) : z j = x j := by
    simp [z,Finset.sum_apply,spike,mul_ite,hj]
  have equal : (U.linear * V.linear) x i = (U.linear * V.linear) z i := by
    change U.apply (V.apply x) i = U.apply (V.apply z) i
    refine Finset.sum_congr rfl fun k hk => congrArg (U.A i k * ·) ?_
    have le : V.width k ≤ n := (Finset.le_sup (f := V.width) hk).trans (le_max_right _ _)
    rw [V.eq x k n le,V.eq z k n le]
    exact Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_range.mp hj)]
  rw [equal]
  change _ = R.apply x i
  rw [R.eq x i n (le_max_left _ _)]
  unfold z
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,h,mul_comm]

theorem rev_product {U V R U' V' R' : Rows} (hu : Rev U U') (hv : Rev V V')
    (hr : Rev R R') (e : U.linear * V.linear = R.linear) :
    V'.linear * U'.linear = R'.linear := by
  refine on_spikes _ _ _ ?_
  intro i j
  let n := max (U.width j) (V'.width i)
  have f (T : Rows) (k l : ℕ) : T.linear (spike k) l = T.A l k := T.spike_eq _ _
  rw [hr,← f,← e]
  change V'.apply (U'.linear (spike j)) i = U.apply (V.linear (spike i)) j
  rw [V'.eq _ i n (le_max_right _ _),U.eq _ j n (le_max_left _ _)]
  exact Finset.sum_congr rfl fun k _ => by rw [f,f,hu,hv,mul_comm]

theorem rev_inverse {U V U' V' : Rows} (hu : Rev U U') (hv : Rev V V')
    (e : U.linear * V.linear = 1) : V'.linear * U'.linear = 1 := by
  have eq : Rev ident ident := fun i j => by simp [ident,eq_comm]
  exact (rev_product hu hv eq (e.trans ident_linear.symm)).trans ident_linear

end Block
end Krylov
end TQ.Bands
end
