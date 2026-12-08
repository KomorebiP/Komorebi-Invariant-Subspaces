import KomorebiLp.Sewing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Recover a cyclic basis from span generation and the nilpotence order. -/

namespace KomorebiLp.CyclicBasis

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem exists_basis (S : E →L[𝕜] E) (e : E) {n : ℕ} (hn : 0 < n)
    (hfin : Module.finrank 𝕜 E = n) (hnil : S ^ n = 0)
    (hcyclic : ∀ M : Submodule 𝕜 E, (∀ v ∈ M, S v ∈ M) → e ∈ M → M = ⊤) :
    ∃ b : Basis (Fin n) 𝕜 E, ∀ i, b i = (S ^ i.val) e := by
  let f (i : Fin n) := (S ^ i.val) e
  let M := Submodule.span 𝕜 (Set.range f)
  have he : e ∈ M := by
    have hm : f ⟨0, hn⟩ ∈ M := Submodule.subset_span (Set.mem_range_self (⟨0, hn⟩ : Fin n))
    simpa [f, one_apply_eq_self] using hm
  have hstable (v : E) (hv : v ∈ M) : S v ∈ M := by
    refine Submodule.span_induction (p := fun v _ => S v ∈ M) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      change S ((S ^ i.val) e) ∈ M
      rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hi : i.val + 1 < n
      · exact Submodule.subset_span (Set.mem_range_self (⟨i.val + 1, hi⟩ : Fin n))
      · rw [show i.val + 1 = n by have hi' := i.isLt; omega, hnil, zero_apply]
        exact M.zero_mem
    · simp [M.zero_mem]
    · intro x y _ _ hx hy
      rw [map_add]
      exact M.add_mem hx hy
    · intro a x _ hx
      rw [map_smul]
      exact M.smul_mem a hx
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range f) := (hcyclic M hstable he).ge
  have hcard : Fintype.card (Fin n) = Module.finrank 𝕜 E := by simp [hfin]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank f hspan hcard, fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank f hspan hcard) i⟩

end KomorebiLp.CyclicBasis
