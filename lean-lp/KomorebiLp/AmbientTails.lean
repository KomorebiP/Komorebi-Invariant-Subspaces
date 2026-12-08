import KomorebiLp.Ambient

/-! Compatible ambient algebra embeddings for every starting stage. -/

namespace KomorebiLp.AmbientTails

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (K : ℕ → Submodule 𝕜 E)
variable (repetition : ∀ n, (K n →L[𝕜] K n) →ₐ[𝕜] (K (n + 1) →L[𝕜] K (n + 1)))

def along {i j : ℕ} (h : i ≤ j) : (K i →L[𝕜] K i) →ₐ[𝕜] (K j →L[𝕜] K j) :=
  Nat.leRec (motive := fun j _ => (K i →L[𝕜] K i) →ₐ[𝕜] (K j →L[𝕜] K j))
    (AlgHom.id _ _) (fun n _ A => (repetition n).comp A) h

@[simp] theorem along_self (i : ℕ) : along K repetition (le_refl i) = AlgHom.id _ _ :=
  Nat.leRec_self _ _

theorem along_succ {i j : ℕ} (h : i ≤ j) :
    along K repetition (Nat.le.step h) = (repetition j).comp (along K repetition h) := by
  unfold along
  rw [Nat.leRec_succ]

theorem along_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (along K repetition hjk).comp (along K repetition hij) = along K repetition (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [along_succ K repetition h, along_succ K repetition (hij.trans h), AlgHom.comp_assoc, ih]

theorem along_norm (hnorm : ∀ n (A : K n →L[𝕜] K n), ‖repetition n A‖ = ‖A‖)
    {i j : ℕ} (h : i ≤ j) (A : K i →L[𝕜] K i) : ‖along K repetition h A‖ = ‖A‖ := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih => rw [along_succ K repetition h, AlgHom.comp_apply, hnorm, ih]

variable (hK : Monotone K)
variable (hstep : ∀ n (A : K n →L[𝕜] K n) (x : K n),
  repetition n A (Submodule.inclusion (hK (Nat.le_succ n)) x) =
    Submodule.inclusion (hK (Nat.le_succ n)) (A x))

include hstep in
theorem along_intertwine {i j : ℕ} (h : i ≤ j) (A : K i →L[𝕜] K i) (x : K i) :
    along K repetition h A (Submodule.inclusion (hK h) x) =
      Submodule.inclusion (hK h) (A x) := by
  induction j, h using Nat.le_induction with
  | base => rw [along_self]; rfl
  | succ j h ih =>
    rw [along_succ K repetition h, AlgHom.comp_apply]
    change repetition j (along K repetition h A)
      (Submodule.inclusion (hK (Nat.le_succ j)) (Submodule.inclusion (hK h) x)) =
      Submodule.inclusion (hK (Nat.le_succ j)) (Submodule.inclusion (hK h) (A x))
    rw [hstep, ih]

variable [CompleteSpace E]
variable (hnorm : ∀ n (A : K n →L[𝕜] K n), ‖repetition n A‖ = ‖A‖)
variable (hd : Dense (↑(⨆ n, K n) : Set E))

noncomputable def representation (i : ℕ) : Ambient.Representation
    (fun n => K (i + n)) (fun _ _ h => hK (Nat.add_le_add_left h i)) (K i →L[𝕜] K i) where
  stage n := along K repetition (Nat.le_add_right i n)
  compat A j k h x := by
    have hc : along K repetition (Nat.add_le_add_left h i) (along K repetition (Nat.le_add_right i j) A) =
        along K repetition (Nat.le_add_right i k) A :=
      DFunLike.congr_fun (along_comp K repetition (Nat.le_add_right i j) (Nat.add_le_add_left h i)) A
    rw [← hc]
    exact along_intertwine K repetition hK hstep _ _ x
  norm_le A n := (along_norm K repetition hnorm (Nat.le_add_right i n) A).le

noncomputable def embedding (i : ℕ) : (K i →L[𝕜] K i) →ₐ[𝕜] (E →L[𝕜] E) :=
  (representation K repetition hK hstep hnorm i).ambientAlg (Ambient.dense_tail K hK hd i)

theorem embedding_apply {i j : ℕ} (h : i ≤ j) (A : K i →L[𝕜] K i) (x : K j) :
    embedding K repetition hK hstep hnorm hd i A x = (along K repetition h A x : E) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (representation K repetition hK hstep hnorm i).ambient_apply (Ambient.dense_tail K hK hd i) A k x

theorem embedding_norm (i : ℕ) (A : K i →L[𝕜] K i) : ‖embedding K repetition hK hstep hnorm hd i A‖ = ‖A‖ :=
  (representation K repetition hK hstep hnorm i).norm_ambient_eq (Ambient.dense_tail K hK hd i) A 0
    (along_norm K repetition hnorm (le_refl i) A)

theorem embedding_step (i : ℕ) (A : K i →L[𝕜] K i) :
    embedding K repetition hK hstep hnorm hd (i + 1) (repetition i A) = embedding K repetition hK hstep hnorm hd i A := by
  refine Ambient.ext_on_stages (fun n => K (i + 1 + n))
    (fun _ _ h => hK (Nat.add_le_add_left h (i + 1))) (Ambient.dense_tail K hK hd (i + 1)) ?_
  intro n x
  have h₁ : i + 1 ≤ i + 1 + n := by omega
  have h₀ : i ≤ i + 1 + n := by omega
  rw [embedding_apply K repetition hK hstep hnorm hd h₁, embedding_apply K repetition hK hstep hnorm hd h₀]
  have he : along K repetition (Nat.le_succ i) A = repetition i A := by
    rw [along_succ K repetition (le_refl i), along_self, AlgHom.comp_apply, AlgHom.id_apply]
  rw [← he]
  exact congrArg (fun T : K (i + 1 + n) →L[𝕜] K (i + 1 + n) => (T x : E))
    (DFunLike.congr_fun (along_comp K repetition (Nat.le_succ i) h₁) A)

end KomorebiLp.AmbientTails
