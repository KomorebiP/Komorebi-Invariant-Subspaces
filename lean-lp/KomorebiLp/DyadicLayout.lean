import KomorebiLp.ChartRange
import KomorebiLp.FiniteCoupling
import Mathlib.Data.Fintype.EquivFin

/-! Put the two children of each old cell into the first and last slots. -/

namespace KomorebiLp.DyadicLayout

open SlotOperators
open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev Coordinates (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (d : ℕ) :=
  PiLp p (fun _ : Fin d => 𝕜)

def cellIndex {N d : ℕ} (a : Fin (N + 1) × Fin d) : ℕ :=
  if a.1 = 0 then 2 * a.2.val else if a.1 = Fin.last N then 2 * a.2.val + 1
  else (a.1.val + 1) * d + a.2.val

theorem first_ne_last {N : ℕ} (hN : 0 < N) : (0 : Fin (N + 1)) ≠ Fin.last N := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh
  omega

theorem cellIndex_bound {N d : ℕ} (hN : 0 < N) (a : Fin (N + 1) × Fin d) :
    cellIndex a < d * (N + 1) := by
  have hi := a.2.isLt
  have hm := Nat.mul_le_mul_left d (show 2 ≤ N + 1 by omega)
  rw [Nat.mul_comm d 2] at hm
  unfold cellIndex
  split_ifs with h₀ h₁
  · omega
  · omega
  · have hs : a.1.val < N := Fin.val_lt_last h₁
    have ht := Nat.mul_le_mul_right d (show a.1.val + 2 ≤ N + 1 by omega)
    rw [Nat.add_mul, show 2 * d = d + d by omega, Nat.mul_comm (N + 1) d] at ht
    rw [Nat.add_mul, one_mul]
    omega

theorem cellIndex_injective {N d : ℕ} :
    Function.Injective (cellIndex (N := N) (d := d)) := by
  intro a b h
  have hapos := a.2.isLt
  have hbpos := b.2.isLt
  have hd : 0 < d := by omega
  have hbase (i : Fin (N + 1)) (hi : i ≠ 0) : 2 * d ≤ (i.val + 1) * d :=
    Nat.mul_le_mul_right d (by have := Fin.pos_iff_ne_zero.mpr hi; omega)
  unfold cellIndex at h
  by_cases ha₀ : a.1 = 0 <;> by_cases hb₀ : b.1 = 0
  · simp only [ha₀, hb₀, ite_true] at h
    exact Prod.ext (ha₀.trans hb₀.symm) (Fin.ext (by omega))
  · by_cases hb₁ : b.1 = Fin.last N
    · rw [ite_eq_left ha₀, ite_eq_right hb₀, ite_eq_left hb₁] at h
      omega
    · simp only [ha₀, hb₀, hb₁, ite_true, ite_false] at h
      have := hbase b.1 hb₀; omega
  · by_cases ha₁ : a.1 = Fin.last N
    · rw [ite_eq_right ha₀, ite_eq_left hb₀, ite_eq_left ha₁] at h
      omega
    · simp only [ha₀, hb₀, ha₁, ite_true, ite_false] at h
      have := hbase a.1 ha₀; omega
  · by_cases ha₁ : a.1 = Fin.last N <;> by_cases hb₁ : b.1 = Fin.last N
    · rw [ite_eq_right ha₀, ite_eq_right hb₀, ite_eq_left ha₁, ite_eq_left hb₁] at h
      exact Prod.ext (ha₁.trans hb₁.symm) (Fin.ext (by omega))
    · rw [ite_eq_right ha₀, ite_eq_right hb₀, ite_eq_left ha₁, ite_eq_right hb₁] at h
      have := hbase b.1 hb₀; omega
    · rw [ite_eq_right ha₀, ite_eq_right hb₀, ite_eq_right ha₁, ite_eq_left hb₁] at h
      have := hbase a.1 ha₀; omega
    · rw [ite_eq_right ha₀, ite_eq_right hb₀, ite_eq_right ha₁, ite_eq_right hb₁] at h
      have div_index (i : Fin (N + 1)) (j : Fin d) : ((i.val + 1) * d + j.val) / d = i.val + 1 := by
        rw [Nat.add_comm, Nat.mul_comm (i.val + 1) d, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt j.isLt, zero_add]
      have he := congrArg (fun x : ℕ => x / d) h
      rw [div_index, div_index] at he
      have hf : a.1 = b.1 := Fin.ext (by omega)
      exact Prod.ext hf (Fin.ext (by rw [hf] at h; omega))

noncomputable def layout {N d : ℕ} (hN : 0 < N) : Fin (N + 1) × Fin d ≃ Fin (d * (N + 1)) :=
  Equiv.ofBijective (fun a => ⟨cellIndex a, cellIndex_bound hN a⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => cellIndex_injective (congrArg Fin.val h), by simp [Nat.mul_comm]⟩)

@[simp] theorem layout_first {N d : ℕ} (hN : 0 < N) (j : Fin d) :
    (layout hN (0, j)).val = 2 * j.val := by
  change cellIndex ((0 : Fin (N + 1)), j) = _
  simp [cellIndex]

@[simp] theorem layout_last {N d : ℕ} (hN : 0 < N) (j : Fin d) :
    (layout hN (Fin.last N, j)).val = 2 * j.val + 1 := by
  change cellIndex (Fin.last N, j) = _
  simp only [cellIndex, (first_ne_last hN).symm, ite_false, ite_true]

noncomputable def flatten {N d : ℕ} (hN : 0 < N) :
    Slots p (Fin (N + 1)) (Coordinates 𝕜 p d) ≃ₗᵢ[𝕜] Coordinates 𝕜 p (d * (N + 1)) :=
  (LinearIsometryEquiv.piLpCurry 𝕜 p (fun (_ : Fin (N + 1)) (_ : Fin d) => 𝕜)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft p 𝕜 𝕜 ((Equiv.sigmaEquivProd _ _).trans (layout hN)))

theorem flatten_single {N d : ℕ} (hN : 0 < N) (s : Fin (N + 1)) (i : Fin d) (a : 𝕜) :
    flatten (p := p) hN (PiLp.single p s (PiLp.single p i a)) = PiLp.single p (layout hN (s, i)) a := by
  classical
  have hc : (LinearIsometryEquiv.piLpCurry 𝕜 p (fun (_ : Fin (N + 1)) (_ : Fin d) => 𝕜)).symm
      (PiLp.single p s (PiLp.single p i a)) = PiLp.single p (⟨s, i⟩ : Σ (_ : Fin (N + 1)), Fin d) a := by
    ext ⟨j, k⟩
    change ((PiLp.single (β := fun _ => Coordinates 𝕜 p d) p s (PiLp.single p i a)) j) k =
      (PiLp.single (β := fun _ => 𝕜) p (⟨s, i⟩ : Σ (_ : Fin (N + 1)), Fin d) a) ⟨j, k⟩
    by_cases hj : j = s
    · subst j
      rw [PiLp.single_eq_same]
      by_cases hk : k = i
      · subst k; simp only [PiLp.single_eq_same]
      · have hne : (⟨s, k⟩ : Σ (_ : Fin (N + 1)), Fin d) ≠ ⟨s, i⟩ := by simpa using hk
        rw [PiLp.single_eq_of_ne p hk, PiLp.single_eq_of_ne p hne]
    · have hne : (⟨j, k⟩ : Σ (_ : Fin (N + 1)), Fin d) ≠ ⟨s, i⟩ := fun h => hj (congrArg Sigma.fst h)
      rw [PiLp.single_eq_of_ne p hj, PiLp.single_eq_of_ne p hne]
      rfl
  rw [flatten, LinearIsometryEquiv.trans_apply, hc, LinearIsometryEquiv.piLpCongrLeft_single]
  rfl

end KomorebiLp.DyadicLayout
