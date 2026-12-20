module
public import PhysicalEstimates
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


/-- Any cut after block H separates the inputs of the two sides. -/
def Local (H : ℕ) (T : Module.End ℂ Blocks) :=
  ∀ n > H, ∀ (x y : Blocks) (i : ℕ), (∀ j, (j < n ↔ i < n) → x j = y j) → T x i = T y i

theorem Local.mul {T R : Module.End ℂ Blocks} (hT : Local H T) (hR : Local H R) :
    Local H (T*R) := by
  intro n hn x y i h
  exact hT n hn _ _ i fun j hj => hR n hn x y j fun k hk => h k (hk.trans hj)

theorem local_repeat (H : ℕ) (a : Op Space) : Local H (repeated a) := by
  intro n _ x y i h
  exact congrArg a (h i Iff.rfl)

theorem local_matrix {T : Module.End ℂ Blocks} (B : BlockMatrix H)
    (h : ∀ x, T x = action B x) : Local H T := by
  intro n hn x y i e
  rw [h,h,action,action]
  split
  · exact Finset.sum_congr rfl fun k _ => by rw [e k.val (iff_of_true (by omega) (by omega))]
  · exact e i Iff.rfl

theorem Local.split {T : Module.End ℂ Blocks} (h : Local H T) (hd : 0 < d)
    {n : ℕ} (hn : H < n) (x y : Seq) (i : ℕ)
    (he : ∀ j, (j < n*d ↔ i < n*d) → x j = y j) :
    asSeq d T x i = asSeq d T y i := by
  have e : T (chunk d x) (i/d) = T (chunk d y) (i/d) := by
    refine h n hn _ _ _ ?_
    intro j hj
    ext k
    rw [chunk_at,chunk_at]
    split
    next hk =>
      apply he
      rw [← Nat.div_lt_iff_lt_mul hd,← Nat.div_lt_iff_lt_mul hd,add_comm,
        Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hk,zero_add]
      exact hj
    · rfl
  exact congrArg (fun a : Space => a (i%d)) e

theorem Local.cross {T : Module.End ℂ Blocks} (h : Local H T) (hd : 0 < d)
    {n : ℕ} (hn : H < n) {i j : ℕ} (he : ¬ (j < n*d ↔ i < n*d)) :
    asSeq d T (spike j) i = 0 := by
  have e := h.split hd hn (spike j) 0 i fun k hk => by
    rw [spike,ite_eq_right (show k ≠ j by rintro rfl;exact he hk)]
    rfl
  rw [e,map_zero];rfl

def width (d H i : ℕ) := (i+H+1)*d

theorem width_gt (hd : 0 < d) (H i : ℕ) : i < width d H i :=
  lt_of_lt_of_le (by omega : i < i+H+1) (Nat.le_mul_of_pos_right _ hd)

variable {T : Module.End ℂ Blocks} {b : ℝ}

def rowsOf (hd : 0 < d) (h : Local H T) (hb : 0 < b)
    (s : Schur (asSeq d T) b) : Rows where
  A i j := asSeq d T (spike j) i
  cap := b
  pos := hb
  width := width d H
  finite i j hj := by
    have e := width_gt hd H i
    unfold width at e hj
    exact h.cross hd (by omega : H < i+H+1) (by omega)
  rows n i := by
    exact (Fin.sum_univ_eq_sum_range (fun j => ‖asSeq d T (spike j) i.val‖) n).trans_le
      (s.1 i.val n)
  cols n j := by
    exact (Fin.sum_univ_eq_sum_range (fun i => ‖asSeq d T (spike j.val) i‖) n).trans_le
      (s.2 j.val n)

theorem rowsOf_linear (hd : 0 < d) (h : Local H T) (hb : 0 < b)
    (s : Schur (asSeq d T) b) :
    (rowsOf hd h hb s).linear = asSeq d T := by
  ext x i
  let n := i+H+1
  let y := ∑ j ∈ Finset.range (n*d), x j • spike j
  have h' : i < n*d := width_gt hd H i
  have e : asSeq d T y i = asSeq d T x i := by
    apply h.split hd (by unfold n;omega : H < n)
    intro j hj
    simp [y,Finset.sum_apply,spike,mul_ite,hj.mpr h']
  rw [← e]
  change ∑ j ∈ Finset.range (n*d), asSeq d T (spike j) i * x j = _
  unfold y
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,mul_comm];rfl

end Block
end Krylov
end TQ.Bands
end
