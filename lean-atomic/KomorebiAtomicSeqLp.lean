import KomorebiAtomicAssembly
import TransitiveOperators.SeqSpace.Embedding
import TransitiveOperators.SeqSpace.Weights

/-! The remaining finite-stage input for a checked theorem on the actual
counting-measure sequence spaces, together with its checked consequences. -/

noncomputable section

open Polynomial
open scoped ENNReal

namespace KomorebiAtomic

open TransitiveOperators TowerEmbedding

/-- The signed construction must supply this stage data. The limit, orbit
comparison, telescoping, and target recurrence are consequences. -/
structure WeightedStageCertificate (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) where
  tower : SeqTower p α ω
  coordinates : InitCoords p tower.J
  stages : ZeroMiddleStages tower
  denseSeq : ∀ n, ℕ → tower.E n
  denseRange : ∀ n, DenseRange (denseSeq n)
  field : ∀ (_N m : ℕ), tower.E m → (tower.E m →L[ℂ] tower.E m)
  orderTwo : ∀ N m z, ∃ f : ℂ[X],
    f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ field N m z = aeval (stages.op m) f
  fieldBound : ∀ N, ∃ B : ℝ, 0 ≤ B ∧
    ∀ m z y, tower.ny m (field N m z y) ≤ B * tower.ny m y
  cost : ℕ → ℝ
  hasCost : ∀ m, HasCoefficientCost m (stages.op m) (cost m)
  coefficientBudget : ∀ m, cost m * stages.radius m ≤ stageScale m
  error : ℕ → ℝ
  errorSummable : Summable error
  errorNonneg : ∀ n, 0 ≤ error n
  start : ∀ N z, field N N z z = 0
  step : ∀ N K (z : tower.E (N + K + 1)), ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1 →
    ‖field N (N + K + 1) z z - (tower.step (N + K)).dmap (fun y => field N (N + K) y y) z -
      tower.grpH (scheduledTargets denseSeq) N K z‖ ≤ error (N + K + 1)
  diff : tower.DiffIneq (scheduledTargets denseSeq) error (fun N K z => field N (N + K) z z)

namespace WeightedStageCertificate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ}

theorem onCompletion (C : WeightedStageCertificate p α ω) (hw : SeqWeights p α ω)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (embedding : TowerEmbedding C.tower.J X) :
    ∃ T : X →L[ℂ] X, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨π⟩ := C.tower.exists_truncation embedding
  exact exists_weighted_atomic_limit_of_stage_recurrence C.stages embedding π hw
    (scheduledTargets C.denseSeq) C.field C.orderTwo C.fieldBound C.cost C.hasCost C.coefficientBudget
    C.error C.errorSummable C.errorNonneg (scheduledTargets_recur C.denseSeq C.denseRange)
    C.start C.step C.diff

theorem onSeqLp (C : WeightedStageCertificate p α ω) (hw : SeqWeights p α ω)
    (hp : p ≠ ⊤) : ∃ T : SeqLp p →L[ℂ] SeqLp p,
      ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨embedding⟩ := C.coordinates.nonempty_towerEmbedding_seqLp hp
  exact C.onCompletion hw embedding

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Specialization to the user's counting-measure ℓ³ target. -/
theorem onEllThree (C : WeightedStageCertificate 3 lpAlpha lpOmega) :
    ∃ T : SeqLp 3 →L[ℂ] SeqLp 3, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T :=
  C.onSeqLp (seqWeights_lp 3 (by norm_num) (by norm_num)) (by norm_num)

theorem onEllOne (C : WeightedStageCertificate 1 l1Alpha l1Omega) :
    ∃ T : SeqLp 1 →L[ℂ] SeqLp 1, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T :=
  C.onSeqLp seqWeights_l1 ENNReal.one_ne_top

theorem onC0 (C : WeightedStageCertificate ⊤ lpAlpha lpOmega) :
    ∃ T : C0 →L[ℂ] C0, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨embedding⟩ := C.coordinates.nonempty_towerEmbedding_c0
  exact C.onCompletion seqWeights_c0 embedding

end WeightedStageCertificate
end KomorebiAtomic

#print axioms KomorebiAtomic.WeightedStageCertificate.onSeqLp
#print axioms KomorebiAtomic.WeightedStageCertificate.onEllThree
#print axioms KomorebiAtomic.WeightedStageCertificate.onEllOne
#print axioms KomorebiAtomic.WeightedStageCertificate.onC0
