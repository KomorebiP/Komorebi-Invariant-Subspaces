import KomorebiLp.PositiveAffineNorm
import KomorebiLp.PositivePreadjoint
import KomorebiLp.WeakEndpoint

/-! The weighted transpose identity for the concrete \(L^\infty,L^1\) stage pairing. -/

namespace KomorebiLp.PositiveAffinePairing

open MeasureTheory Set PositiveCompanion WeightedSuccessor PositivePreadjoint PositiveAffineNorm
open scoped ENNReal

variable {d : ℕ}

theorem integral_cell_fibers (cells : Fin d → Cell) (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (g : ℝ → ℂ) (hg : ∀ i, IntegrableOn g (Ico (cells i).left (cells i).right)) :
    (∫ x in ⋃ i, Ico (cells i).left (cells i).right, g x) =
      ∫ u in Ico (0 : ℝ) 1, ∑ i, ((cells i).length : ℂ) * g ((cells i).affine u) := by
  have hEmb (i : Fin d) : MeasurableEmbedding (cells i).affine := by
    apply (cells i).affine_measurable.measurableEmbedding
    intro a b he
    exact mul_left_cancel₀ (hpos i).ne' (add_left_cancel he)
  have hInt (i : Fin d) : Integrable (fun u => g ((cells i).affine u))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    have h1 := (((cells i).affine_measurePreserving (hpos i)).integrable_comp_emb (hEmb i)).mpr (hg i)
    exact (integrable_smul_measure (by simp [(hpos i).not_ge]) ENNReal.ofReal_ne_top).mp h1
  rw [integral_iUnion_fintype (fun _ => measurableSet_Ico) disjoint hg]
  rw [integral_finsetSum (f := fun i u => ((cells i).length : ℂ) *
      g ((cells i).affine u)) Finset.univ (fun i _ => (hInt i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  have h := ((cells i).affine_measurePreserving (hpos i)).integral_comp (hEmb i) g
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hpos i).le] at h
  exact h.symm

theorem integral_cellAction_adjoint (cells : Fin d → Cell)
    (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : MatrixOp d) (f g : ℝ → ℂ)
    (hleft : ∀ i, IntegrableOn (fun x => cellAction cells (Matrix.of (entry A)) f x * g x)
      (Ico (cells i).left (cells i).right))
    (hright : ∀ i, IntegrableOn
      (fun x => f x * cellAction cells (Matrix.of (entry (transpose (fun j => (cells j).length) A))) g x)
      (Ico (cells i).left (cells i).right)) :
    (∫ x in ⋃ i, Ico (cells i).left (cells i).right,
      cellAction cells (Matrix.of (entry A)) f x * g x) =
    ∫ x in ⋃ i, Ico (cells i).left (cells i).right,
      f x * cellAction cells (Matrix.of (entry (transpose (fun j => (cells j).length) A))) g x := by
  rw [integral_cell_fibers cells hpos disjoint _ hleft,
    integral_cell_fibers cells hpos disjoint _ hright]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ico (0 : ℝ) 1) measurableSet_Ico] with u hu
  let fv : K d := WithLp.toLp 2 (fun i : Fin d => f ((cells i).affine u))
  let gv : K d := WithLp.toLp 2 (fun i : Fin d => g ((cells i).affine u))
  have hval (B : MatrixOp d) (a : ℝ → ℂ) (i : Fin d) :
      cellAction cells (Matrix.of (entry B)) a ((cells i).affine u) =
        B (WithLp.toLp 2 (fun j : Fin d => a ((cells j).affine u))) i := by
    have hi : (cells i).affine u ∈ Ico (cells i).left (cells i).right := by
      change u ∈ (cells i).affine ⁻¹' Ico (cells i).left (cells i).right
      rwa [(cells i).affine_preimage (hpos i)]
    rw [cellAction_on_cell cells disjoint _ _ hi, apply_eq_sum_entry]
    apply Finset.sum_congr rfl
    intro j _
    change entry B i j * a (((cells i).transport (cells j) ∘ (cells i).affine) u) =
      a ((cells j).affine u) * entry B i j
    rw [congrFun ((cells i).transport_comp_affine (cells j) (hpos i)) u, mul_comm]
  simp only [hval, ← mul_assoc]
  exact weighted_pair_transpose (fun i => (cells i).length) hpos A fv gv

end KomorebiLp.PositiveAffinePairing
