import KomorebiLp.PositiveCells
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Pointwise positivity of the affine actions and closure of the positive cone. -/

namespace KomorebiLp.PositiveCone

open MeasureTheory Set PositiveCompanion
open scoped ComplexOrder ENNReal Topology

private theorem complex_mul_nonneg {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by
  obtain ⟨haR, haI⟩ := Complex.nonneg_iff.mp ha
  obtain ⟨hbR, hbI⟩ := Complex.nonneg_iff.mp hb
  rw [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, ← haI, ← hbI]
  simpa using mul_nonneg haR hbR

private theorem complex_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    obtain ⟨ha, hb⟩ := Complex.nonneg_iff.mp (h j (Finset.mem_insert_self _ _))
    obtain ⟨hc, hd⟩ := Complex.nonneg_iff.mp (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Complex.nonneg_iff, Complex.add_re, Complex.add_im, ← hb, ← hd, zero_add]
    exact ⟨add_nonneg ha hc, rfl⟩

theorem cellAction_nonneg {ι : Type*} [Fintype ι] (cells : ι → Cell)
    (hpos : ∀ i, 0 < (cells i).length)
    (disjoint : Pairwise fun i j => Disjoint (Ico (cells i).left (cells i).right)
      (Ico (cells j).left (cells j).right))
    (A : Matrix ι ι ℂ) (hA : ∀ i j, 0 ≤ A i j)
    {U : Set ℝ} (hU : ∀ i, Ico (cells i).left (cells i).right ⊆ U)
    {f : ℝ → ℂ} (hf : ∀ᵐ x ∂volume.restrict U, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict U, 0 ≤ cellAction cells A f x := by
  have h i j :
      ∀ᵐ x ∂volume, x ∈ Ico (cells i).left (cells i).right →
        0 ≤ f ((cells i).transport (cells j) x) := by
    apply (ae_restrict_iff' measurableSet_Ico).mp
    exact ((cells i).transport_quasiMeasurePreserving (cells j) (hpos i) (hpos j)
      (hU j)).tendsto_ae.eventually hf
  have h' := ae_all_iff.mpr (fun i : ι => ae_all_iff.mpr (fun j : ι => h i j))
  filter_upwards [h'.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le] with x hx
  by_cases hx' : ∃ i, x ∈ Ico (cells i).left (cells i).right
  · obtain ⟨i, hi⟩ := hx'
    rw [cellAction_on_cell cells disjoint _ _ hi]
    exact complex_sum_nonneg _ _ fun j _ => complex_mul_nonneg (hA i j) (hx i j hi)
  · push Not at hx'
    rw [cellAction_off_cells _ _ _ hx']

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem isClosed_nonnegative : IsClosed {f : Lp ℂ p ν | ∀ᵐ x ∂ν, 0 ≤ f x} := by
  apply IsSeqClosed.isClosed
  intro f g hf hlim
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hc : IsClosed {z : ℂ | 0 ≤ z} := by
    simp only [Complex.nonneg_iff, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  have hfa : ∀ᵐ x ∂ν, ∀ n, 0 ≤ f n x := ae_all_iff.mpr hf
  filter_upwards [hfa, hφ] with x hx hconv
  exact hc.mem_of_tendsto hconv (Filter.Eventually.of_forall fun n => hx (φ n))

end KomorebiLp.PositiveCone
