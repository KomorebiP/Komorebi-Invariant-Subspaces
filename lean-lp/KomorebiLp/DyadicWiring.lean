import KomorebiLp.DyadicLayout
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Exact dyadic inclusions and repetitions of finite-stage operators. -/

namespace KomorebiLp.DyadicWiring

open SlotOperators DyadicStages DyadicLayout
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Conjugation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

noncomputable abbrev conjugate (e : E ≃ₗᵢ[𝕜] F) : (E →L[𝕜] E) ≃ₐ[𝕜] (F →L[𝕜] F) :=
  e.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv

@[simp] theorem conjugate_apply (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) (x : F) :
    conjugate e A x = e (A (e.symm x)) := rfl

theorem norm_conjugate_le (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) : ‖conjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [conjugate_apply, e.norm_map, ← e.symm.norm_map x]
  exact A.le_opNorm _

theorem norm_conjugate (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) : ‖conjugate e A‖ = ‖A‖ := by
  refine (norm_conjugate_le e A).antisymm ?_
  have h := norm_conjugate_le e.symm (conjugate e A)
  have he : conjugate e.symm (conjugate e A) = A := by
    ext x
    simp
  rwa [he] at h

noncomputable def endpointEmbed {N : ℕ} (c : 𝕜) : E →L[𝕜] Slots p (Fin (N + 1)) E :=
  c • (FiniteCoupling.insert 0 + FiniteCoupling.insert (Fin.last N))

omit [Fact (1 ≤ p)] in
theorem insert_apply {N : ℕ} (i : Fin (N + 1)) (x : E) :
    FiniteCoupling.insert (𝕜 := 𝕜) (p := p) i x = PiLp.single p i x := rfl

theorem endpointEmbed_apply {N : ℕ} (c : 𝕜) (x : E) :
    endpointEmbed (p := p) (N := N) c x = c • (PiLp.single p 0 x + PiLp.single p (Fin.last N) x) := by
  simp only [endpointEmbed, smul_apply, add_apply, insert_apply]

theorem replicate_insert {N : ℕ} (A : E →L[𝕜] E) (i : Fin (N + 1)) (x : E) :
    (replicate (p := p) (ι := Fin (N + 1)) A) (FiniteCoupling.insert (𝕜 := 𝕜) i x) =
      FiniteCoupling.insert (𝕜 := 𝕜) i (A x) := by
  ext j
  simp only [insert_apply, replicate_apply]
  by_cases h : j = i <;> simp [h]

theorem replicate_embed {N : ℕ} (c : 𝕜) (A : E →L[𝕜] E) (x : E) :
    (replicate (p := p) (ι := Fin (N + 1)) A) (endpointEmbed c x) = endpointEmbed c (A x) := by
  simp only [endpointEmbed, smul_apply, add_apply, map_smul, map_add, replicate_insert]

end Conjugation

noncomputable def slotChart (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N) :
    Slots p (Fin (N + 1)) (Coordinates 𝕜 p d) ≃ₗᵢ[𝕜] stage 𝕜 p (n + 1) (d * (N + 1)) :=
  (flatten hN).trans (dyadicEquiv hp (n + 1) (d * (N + 1)))

theorem slotChart_value (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N)
    (v : Slots p (Fin (N + 1)) (Coordinates 𝕜 p d)) :
    (slotChart hp n hN v : HalfLineLp 𝕜 p) =
      StepSpace.dyadicChart hp (n + 1) (d * (N + 1)) (flatten hN v) := rfl

noncomputable def scale (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) : 𝕜 :=
  (normalization p n : 𝕜) / (normalization p (n + 1) : 𝕜)

theorem include_eq (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N)
    (v : Coordinates 𝕜 p d) :
    (slotChart hp n hN (endpointEmbed (scale 𝕜 p n) v) : HalfLineLp 𝕜 p) =
      (dyadicEquiv hp n d v : HalfLineLp 𝕜 p) := by
  classical
  let D := d * (N + 1)
  let e : Coordinates 𝕜 p d →ₗ[𝕜] HalfLineLp 𝕜 p :=
    (StepSpace.dyadicChart hp (n + 1) D).toLinearMap.comp
      ((flatten hN).toLinearEquiv.toLinearMap.comp (endpointEmbed (scale 𝕜 p n)).toLinearMap)
  have he : e = (StepSpace.dyadicChart hp n d).toLinearMap := by
    apply (PiLp.basisFun p 𝕜 (Fin d)).ext
    intro i
    have hD := Nat.mul_le_mul_left d (show 2 ≤ N + 1 by omega)
    rw [Nat.mul_comm d 2] at hD
    have hleft : layout hN (0, i) = (⟨2 * i.val, by have hi := i.isLt; omega⟩ : Fin D) :=
      Fin.ext (layout_first hN i)
    have hright : layout hN (Fin.last N, i) = (⟨2 * i.val + 1, by have hi := i.isLt; omega⟩ : Fin D) :=
      Fin.ext (layout_last hN i)
    simp only [PiLp.basisFun_apply]
    change StepSpace.dyadicChart hp (n + 1) D
      (flatten hN (endpointEmbed (scale 𝕜 p n) (PiLp.single p i 1))) = _
    rw [endpointEmbed_apply, map_smul, map_add, flatten_single, flatten_single, hleft, hright, smul_add]
    have hs (j : Fin D) : scale 𝕜 p n • PiLp.single (β := fun _ => 𝕜) p j 1 =
        PiLp.single (β := fun _ => 𝕜) p j (scale 𝕜 p n * 1) := by
      ext k
      by_cases hk : k = j <;> simp [hk, smul_eq_mul]
    rw [hs, hs]
    exact dyadicChart_refine_single hp n hD i 1
  change e v = _
  rw [he]
  rfl

noncomputable def repeatStage (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N) :
    (stage 𝕜 p n d →L[𝕜] stage 𝕜 p n d) →ₐ[𝕜]
    (stage 𝕜 p (n + 1) (d * (N + 1)) →L[𝕜] stage 𝕜 p (n + 1) (d * (N + 1))) :=
  (conjugate (slotChart hp n hN)).toAlgHom.comp
    ((replicate (p := p) (ι := Fin (N + 1))).comp (conjugate (dyadicEquiv hp n d).symm).toAlgHom)

theorem norm_repeatStage (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N)
    (A : stage 𝕜 p n d →L[𝕜] stage 𝕜 p n d) : ‖repeatStage hp n hN A‖ = ‖A‖ := by
  simp only [repeatStage, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, norm_conjugate, norm_replicate_eq hp]

set_option maxHeartbeats 800000 in
theorem repeatStage_compat (hp : p ≠ ⊤) (n : ℕ) {N d : ℕ} (hN : 0 < N)
    (A : stage 𝕜 p n d →L[𝕜] stage 𝕜 p n d) (x : stage 𝕜 p n d) :
    let inc := Submodule.inclusion (stage_step (𝕜 := 𝕜) (p := p)
      (Nat.mul_comm d 2 ▸ Nat.mul_le_mul_left d (show 2 ≤ N + 1 by omega)) n)
    repeatStage hp n hN A (inc x) = inc (A x) := by
  dsimp only
  let Q := dyadicEquiv (𝕜 := 𝕜) hp n d
  let P := slotChart (𝕜 := 𝕜) (p := p) hp n (d := d) hN
  have he (y : stage 𝕜 p n d) : P (endpointEmbed (scale 𝕜 p n) (Q.symm y)) =
      Submodule.inclusion (stage_step (Nat.mul_comm d 2 ▸ Nat.mul_le_mul_left d (show 2 ≤ N + 1 by omega)) n) y := by
    apply Subtype.ext
    change (slotChart hp n hN (endpointEmbed (scale 𝕜 p n) (Q.symm y)) : HalfLineLp 𝕜 p) = y.val
    rw [include_eq]
    exact congrArg Subtype.val (Q.apply_symm_apply y)
  rw [← he x, ← he (A x)]
  change (conjugate P (replicate (conjugate Q.symm A))) (P (endpointEmbed _ (Q.symm x))) = _
  rw [conjugate_apply, P.symm_apply_apply, replicate_embed, conjugate_apply]
  simp

end KomorebiLp.DyadicWiring
