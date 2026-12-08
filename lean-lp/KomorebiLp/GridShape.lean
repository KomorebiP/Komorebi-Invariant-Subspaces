import KomorebiLp.TriangularBasis
import Mathlib.Algebra.Module.LinearMap.End

/-! The leading coordinate of a power of a matrix with one lower subdiagonal. -/

namespace KomorebiLp.GridShape

open Module
open scoped BigOperators

variable {𝕜 K : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
variable {d D : ℕ}

def SupportedThrough (j : ℕ) (x : Fin D → K) : Prop :=
  ∀ k : Fin D, j < k.val → x k = 0

theorem one_step {τ : 𝕜} (Y : End 𝕜 (Fin D → K)) (A : Fin D → Fin D → End 𝕜 K)
    (hm : ∀ x k, Y x k = ∑ l, A k l (x l))
    (hbelow : ∀ k l, l.val + 1 < k.val → A k l = 0)
    (hsub : ∀ k l, l.val + 1 = k.val → A k l = τ • 1)
    (j : Fin D) (x : Fin D → K) (hx : SupportedThrough j.val x) :
    SupportedThrough (j.val + 1) (Y x) ∧
      ∀ (k : Fin D), k.val = j.val + 1 → Y x k = τ • x j := by
  classical
  constructor
  · intro k hk
    rw [hm]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : j.val < l.val
    · simp [hx l hl]
    · rw [hbelow k l (by omega)]
      rfl
  · intro k hk
    rw [hm, Finset.sum_eq_single j]
    · rw [hsub k j hk.symm]
      rfl
    · intro l _ hne
      by_cases hl : j.val < l.val
      · simp [hx l hl]
      · have hval : l.val ≠ j.val := fun h => hne (Fin.ext h)
        rw [hbelow k l (by omega)]
        rfl
    · simp

theorem leading_power {τ : 𝕜} (Y : End 𝕜 (Fin D → K)) (A : Fin D → Fin D → End 𝕜 K)
    (hm : ∀ x k, Y x k = ∑ l, A k l (x l))
    (hbelow : ∀ k l, l.val + 1 < k.val → A k l = 0)
    (hsub : ∀ k l, l.val + 1 = k.val → A k l = τ • 1)
    (hD : 0 < D) (e : K) :
    ∀ j (hj : j < D),
      SupportedThrough j ((Y ^ j) (Pi.single (⟨0, hD⟩ : Fin D) e)) ∧
      (Y ^ j) (Pi.single (⟨0, hD⟩ : Fin D) e) (⟨j, hj⟩ : Fin D) = τ ^ j • e := by
  intro j
  induction j with
  | zero =>
    intro hj
    refine ⟨fun k hk => ?_, by simp⟩
    have hk' : k ≠ (⟨0, hD⟩ : Fin D) := fun he => hk.ne' (congrArg Fin.val he)
    simp [Pi.single_eq_of_ne hk']
  | succ j ih =>
    intro hj
    obtain ⟨hbefore, hdiag⟩ := ih (by omega)
    have he := one_step Y A hm hbelow hsub (⟨j, by omega⟩ : Fin D)
      ((Y ^ j) (Pi.single (⟨0, hD⟩ : Fin D) e)) hbefore
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨he.1, ?_⟩
    rw [he.2 _ rfl, hdiag, smul_smul, pow_succ']

/-- The iterated columns give a basis when the old block has a cyclic basis.
The entries on and above the diagonal of the new multiplier can be arbitrary. -/
theorem grid_basis (T : End 𝕜 K) (e : K) (b : Basis (Fin d) 𝕜 K)
    (hb : ∀ i, b i = (T ^ (i.val : ℕ)) e)
    (Y : End 𝕜 (Fin D → K)) (A : Fin D → Fin D → End 𝕜 K)
    (hm : ∀ x k, Y x k = ∑ l, A k l (x l))
    (hbelow : ∀ k l, l.val + 1 < k.val → A k l = 0)
    {τ : 𝕜} (hτ : τ ≠ 0) (hsub : ∀ k l, l.val + 1 = k.val → A k l = τ • 1)
    (hD : 0 < D) :
    ∃ c : Basis (Fin d × Fin D) 𝕜 (Fin D → K), ∀ i j k,
      c (i, j) k = (T ^ (i.val : ℕ)) ((Y ^ (j.val : ℕ)) (Pi.single (⟨0, hD⟩ : Fin D) e) k) := by
  let v (a : Fin d × Fin D) (k : Fin D) :=
    (T ^ (a.1.val : ℕ)) ((Y ^ (a.2.val : ℕ)) (Pi.single (⟨0, hD⟩ : Fin D) e) k)
  have hlead (i : Fin d) (j : Fin D) : v (i, j) j = τ ^ j.val • b i := by
    dsimp [v]
    rw [(leading_power Y A hm hbelow hsub hD e j j.isLt).2, map_smul, hb]
  have hvanish (i : Fin d) (j k : Fin D) (hjk : j < k) : v (i, j) k = 0 := by
    dsimp [v]
    rw [(leading_power Y A hm hbelow hsub hD e j j.isLt).1 k hjk, map_zero]
  obtain ⟨cb, hcb⟩ := TriangularBasis.exists_basis b v (fun j => τ ^ j.val)
    (fun j => pow_ne_zero j.val hτ) hlead hvanish
  exact ⟨cb, fun i j k => congrFun (hcb (i, j)) k⟩

end KomorebiLp.GridShape
