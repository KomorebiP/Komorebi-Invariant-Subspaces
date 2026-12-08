import KomorebiLp.Limit
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

namespace KomorebiLp
namespace Decay

open Filter
open scoped Topology

/-- Arbitrarily small positive power roots, expressed without division at exponent zero. -/
def FastDecay {A : Type*} [Norm A] [Monoid A] (T : A) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ d : ℕ, 0 < d ∧ ‖T ^ d‖ ≤ r ^ d

theorem geometric_tower_limit {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    (U : ℕ → A) (δ : ℕ → ℝ) (hU : ∀ n, ‖U (n + 1) - U n‖ ≤ δ n)
    (hδ : ∀ n, δ (n + 1) ≤ δ n / 2) :
    ∃ T, Tendsto U atTop (𝓝 T) ∧ ∀ n, ‖T - U n‖ ≤ 2 * δ n := by
  have hiter (n k : ℕ) : δ (n + k) ≤ δ n / (2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      change δ (n + k + 1) ≤ δ n / (2 : ℝ) ^ (k + 1)
      rw [pow_succ, ← div_div]
      exact (hδ (n + k)).trans (div_le_div_of_nonneg_right ih (by norm_num))
  have hshift (n k : ℕ) :
      dist (U (k + n)) (U ((k + 1) + n)) ≤ (2 * δ n) / 2 / 2 ^ k := by
    rw [dist_comm, dist_eq_norm, show k + 1 + n = k + n + 1 by omega]
    calc
      _ ≤ δ (k + n) := hU (k + n)
      _ ≤ δ n / 2 ^ k := by simpa only [Nat.add_comm k n] using hiter n k
      _ = _ := by ring
  have hC : CauchySeq U := by
    apply cauchySeq_of_le_geometric_two (C := 2 * δ 0)
    simpa only [Nat.add_zero] using hshift 0
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨T, hT, fun n => ?_⟩
  have hlim : Tendsto (fun k => U (k + n)) atTop (𝓝 T) :=
    hT.comp (tendsto_add_atTop_nat n)
  have h := dist_le_of_le_geometric_two_of_tendsto₀ (hshift n) hlim
  simpa [dist_eq_norm, norm_sub_rev] using h

theorem fastDecay_of_stages {A : Type*} [NormedRing A] [NormOneClass A]
    (T : A) (U : ℕ → A) (d : ℕ → ℕ) (r : ℕ → ℝ) (hT : ‖T‖ ≤ 1)
    (hU : ∀ n, ‖U n‖ ≤ 1) (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 ≤ r n)
    (hzero : ∀ n, U n ^ d n = 0)
    (htail : ∀ n, (d n : ℝ) * ‖T - U n‖ ≤ r n ^ d n)
    (hlim : Tendsto r atTop (𝓝 0)) :
    FastDecay T := by
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hne : r n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (hr n)] using hn n le_rfl
  refine ⟨d n, hd n, ?_⟩
  exact (Limit.fast_power_bound T (U n) hT (hU n) (d n) (hzero n) (r n) (htail n)).trans
    (pow_le_pow_left₀ (hr n) hne.le _)

theorem spectralRadius_eq_zero {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] (T : A) (h : FastDecay T) :
    spectralRadius 𝕜 T = 0 := by
  apply le_antisymm _ bot_le
  rw [spectralRadius_eq_of_unital]
  apply iSup₂_le
  intro z hz
  have hz0 : z = 0 := by
    by_contra hne
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
    obtain ⟨d, hd, hp⟩ := h (‖z‖ / 2) (by positivity)
    have hzp := spectrum.pow_mem_pow T d hz
    have hle := (spectrum.norm_le_norm_of_mem hzp).trans hp
    rw [norm_pow] at hle
    have hq := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ ‖z‖ / 2) hd.ne').mp hle
    linarith
  simp [hz0]

end Decay
end KomorebiLp
