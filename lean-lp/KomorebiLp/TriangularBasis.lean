import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.Basic

/-! A finite column family with invertible leading blocks is a basis. -/

namespace KomorebiLp.TriangularBasis

open Module Set
open scoped BigOperators

variable {𝕜 K : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
variable {d D : ℕ}

private theorem sum_single (x : Fin D → K) : (∑ j, Pi.single j (x j)) = x := by
  classical
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem span_eq_top (b : Basis (Fin d) 𝕜 K) (v : Fin d × Fin D → Fin D → K)
    (c : Fin D → 𝕜) (hc : ∀ j, c j ≠ 0)
    (hlead : ∀ i j, v (i, j) j = c j • b i)
    (hbelow : ∀ i j k, j < k → v (i, j) k = 0) :
    Submodule.span 𝕜 (Set.range v) = ⊤ := by
  classical
  let W := Submodule.span 𝕜 (Set.range v)
  have hsingle : ∀ j : Fin D, ∀ x : K, Pi.single j x ∈ W := by
    intro j
    induction j using Fin.strong_induction_on with
    | h j ih =>
      have hb (i : Fin d) : Pi.single j (b i) ∈ W := by
        let u := v (i, j) - Pi.single j (c j • b i)
        have hu : u ∈ W := by
          rw [← sum_single u]
          apply W.sum_mem
          intro k _
          by_cases hk : k < j
          · exact ih k hk (u k)
          · have hzero : u k = 0 := by
              rcases eq_or_lt_of_le (le_of_not_gt hk) with he | hlt
              · subst k
                simp [u, hlead i j]
              · simp [u, hbelow i j k hlt, hlt.ne']
            simp [hzero]
        have hv : v (i, j) ∈ W := Submodule.subset_span (Set.mem_range_self (i, j))
        have hv' : Pi.single j (c j • b i) ∈ W := by
          have h := W.sub_mem hv hu
          simpa [u, sub_sub_cancel] using h
        have h := W.smul_mem ((c j)⁻¹) hv'
        change (c j)⁻¹ • (LinearMap.single (R := 𝕜) (φ := fun _ : Fin D => K) j (c j • b i)) ∈ W at h
        rwa [← map_smul, smul_smul, inv_mul_cancel₀ (hc j), one_smul] at h
      intro x
      change LinearMap.single (R := 𝕜) (φ := fun _ : Fin D => K) j x ∈ W
      rw [← b.sum_repr x, map_sum]
      apply W.sum_mem
      intro i _
      rw [map_smul]
      exact W.smul_mem _ (hb i)
  apply top_unique
  intro x _
  change x ∈ W
  rw [← sum_single x]
  exact W.sum_mem fun j _ => hsingle j (x j)

theorem exists_basis (b : Basis (Fin d) 𝕜 K) (v : Fin d × Fin D → Fin D → K)
    (c : Fin D → 𝕜) (hc : ∀ j, c j ≠ 0)
    (hlead : ∀ i j, v (i, j) j = c j • b i)
    (hbelow : ∀ i j k, j < k → v (i, j) k = 0) :
    ∃ e : Basis (Fin d × Fin D) 𝕜 (Fin D → K), ∀ a, e a = v a := by
  let : Module.Finite 𝕜 K := Module.Finite.of_basis b
  let : Module.Free 𝕜 K := Module.Free.of_basis b
  have hsp := span_eq_top b v c hc hlead hbelow
  have hK : finrank 𝕜 K = d := by simpa using (Module.finrank_eq_card_basis b)
  have hdim : Fintype.card (Fin d × Fin D) = finrank 𝕜 (Fin D → K) := by
    simp [Module.finrank_pi_fintype, hK, mul_comm]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hsp.ge hdim, fun a => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

end KomorebiLp.TriangularBasis
