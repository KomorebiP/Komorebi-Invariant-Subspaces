import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Span.Defs

/-! Gluing uniformly bounded compatible linear maps on a dense increasing chain. -/

namespace KomorebiLp.Ambient

open Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

variable (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)

abbrev core : Submodule 𝕜 E := ⨆ n, K n

include hK in
theorem mem_stage {x : E} (hx : x ∈ ⨆ n, K n) : ∃ n, x ∈ K n :=
  (Submodule.mem_iSup_of_directed K
    (fun i j => ⟨max i j, hK (le_max_left i j), hK (le_max_right i j)⟩)).mp hx

include hK in
theorem dense_tail (hd : Dense (↑(⨆ n, K n) : Set E)) (i : ℕ) :
    Dense (↑(⨆ n, K (i + n)) : Set E) := by
  apply hd.mono
  intro x hx
  obtain ⟨n, hn⟩ := mem_stage K hK hx
  exact (le_iSup (fun j => K (i + j)) n) (hK (by omega : n ≤ i + n) hn)

variable (A : ∀ n, K n →ₗ[𝕜] F)
variable (compat : ∀ i j (h : i ≤ j) (x : K i),
  A j (Submodule.inclusion (hK h) x) = A i x)

noncomputable def unionValue (x : core K) : F :=
  A (mem_stage K hK x.property).choose
    ⟨x, (mem_stage K hK x.property).choose_spec⟩

include compat in
omit [CompleteSpace F] in
theorem unionValue_eq (x : core K) (n : ℕ) (hn : (x : E) ∈ K n) :
    unionValue K hK A x = A n ⟨x, hn⟩ := by
  let m := (mem_stage K hK x.property).choose
  have hm : (x : E) ∈ K m := (mem_stage K hK x.property).choose_spec
  change A m ⟨x, hm⟩ = _
  rw [← compat m (max m n) (le_max_left _ _) ⟨x, hm⟩,
    ← compat n (max m n) (le_max_right _ _) ⟨x, hn⟩]
  rfl

include compat in
noncomputable def unionMap : core K →ₗ[𝕜] F where
  toFun := unionValue K hK A
  map_add' x y := by
    obtain ⟨i, hi⟩ := mem_stage K hK x.property
    obtain ⟨j, hj⟩ := mem_stage K hK y.property
    let n := max i j
    have hx : (x : E) ∈ K n := hK (le_max_left i j) hi
    have hy : (y : E) ∈ K n := hK (le_max_right i j) hj
    have hadd : (↑(x + y) : E) ∈ K n := (K n).add_mem hx hy
    rw [unionValue_eq K hK A compat _ n hadd,
      unionValue_eq K hK A compat _ n hx, unionValue_eq K hK A compat _ n hy]
    exact map_add (A n) ⟨x, hx⟩ ⟨y, hy⟩
  map_smul' c x := by
    obtain ⟨n, hn⟩ := mem_stage K hK x.property
    have hs : (↑(c • x) : E) ∈ K n := (K n).smul_mem c hn
    rw [unionValue_eq K hK A compat _ n hs, unionValue_eq K hK A compat _ n hn]
    exact map_smul (A n) c ⟨x, hn⟩

omit [CompleteSpace F] in
theorem norm_unionMap_le (C : ℝ) (hC : ∀ n (x : K n), ‖A n x‖ ≤ C * ‖x‖)
    (x : core K) : ‖unionMap K hK A compat x‖ ≤ C * ‖x‖ := by
  obtain ⟨n, hn⟩ := mem_stage K hK x.property
  change ‖unionValue K hK A x‖ ≤ C * ‖x‖
  rw [unionValue_eq K hK A compat x n hn]
  exact hC n ⟨x, hn⟩

theorem denseRange_subtype (hd : Dense (↑(⨆ n, K n) : Set E)) :
    DenseRange (core K).subtype := by
  change Dense (Set.range (core K).subtype)
  have he : Set.range (core K).subtype = (core K : Set E) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [he]
  exact hd

/-- For one family of maps, its extension from the union of the stages. -/
noncomputable def extend : E →L[𝕜] F :=
  (unionMap K hK A compat).extendOfNorm (⨆ n, K n).subtype

theorem extend_apply (hd : Dense (↑(⨆ n, K n) : Set E)) (C : ℝ)
    (hC : ∀ n (x : K n), ‖A n x‖ ≤ C * ‖x‖) (n : ℕ) (x : K n) :
    extend K hK A compat (x : E) = A n x := by
  let y : core K := ⟨x, (le_iSup K n) x.property⟩
  have hy := LinearMap.extendOfNorm_eq (f := unionMap K hK A compat)
    (denseRange_subtype K hd) ⟨C, norm_unionMap_le K hK A compat C hC⟩ y
  refine hy.trans ?_
  exact unionValue_eq K hK A compat y n x.property

theorem norm_extend_le (hd : Dense (↑(⨆ n, K n) : Set E)) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ n (x : K n), ‖A n x‖ ≤ C * ‖x‖) :
    ‖extend K hK A compat‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_subtype K hd) hC₀
    (norm_unionMap_le K hK A compat C hC)

include hK in
omit [CompleteSpace F] in
theorem ext_on_stages (hd : Dense (↑(⨆ n, K n) : Set E)) {L R : E →L[𝕜] F}
    (h : ∀ n (x : K n), L x = R x) : L = R := by
  ext x
  apply closure_minimal _ (isClosed_eq L.continuous R.continuous) (hd x)
  intro y hy
  obtain ⟨n, hn⟩ := mem_stage K hK hy
  exact h n ⟨y, hn⟩

end KomorebiLp.Ambient

namespace KomorebiLp.Ambient

variable {𝕜 E B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedRing B] [Algebra 𝕜 B]

variable {K : ℕ → Submodule 𝕜 E} {hK : Monotone K}

/-- The finite repetitions of an algebra on a compatible chain of stages. -/
structure Representation (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (B : Type*)
    [NormedRing B] [Algebra 𝕜 B] where
  stage : ∀ n, B →ₐ[𝕜] (K n →L[𝕜] K n)
  compat : ∀ a i j (h : i ≤ j) (x : K i),
    stage j a (Submodule.inclusion (hK h) x) =
      Submodule.inclusion (hK h) (stage i a x)
  norm_le : ∀ a n, ‖stage n a‖ ≤ ‖a‖

namespace Representation

variable (R : Representation K hK B)
variable (hd : Dense (↑(⨆ n, K n) : Set E))

def stageMap (a : B) (n : ℕ) : K n →ₗ[𝕜] E :=
  (K n).subtype.comp (R.stage n a).toLinearMap

omit [CompleteSpace E] in
theorem stageMap_compat (a : B) (i j : ℕ) (h : i ≤ j) (x : K i) :
    R.stageMap a j (Submodule.inclusion (hK h) x) = R.stageMap a i x := by
  exact congrArg Subtype.val (R.compat a i j h x)

omit [CompleteSpace E] in
theorem norm_stageMap_le (a : B) (n : ℕ) (x : K n) :
    ‖R.stageMap a n x‖ ≤ ‖a‖ * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm (R.stage n a) x).trans
    (mul_le_mul_of_nonneg_right (R.norm_le a n) (norm_nonneg x))

noncomputable def ambient (a : B) : E →L[𝕜] E :=
  extend K hK (R.stageMap a) (R.stageMap_compat a)

include hd

theorem ambient_apply (a : B) (n : ℕ) (x : K n) :
    R.ambient a x = (R.stage n a x : E) :=
  extend_apply K hK _ _ hd ‖a‖ (R.norm_stageMap_le a) n x

theorem norm_ambient_le (a : B) : ‖R.ambient a‖ ≤ ‖a‖ :=
  norm_extend_le K hK _ _ hd ‖a‖ (norm_nonneg _) (R.norm_stageMap_le a)

theorem norm_stage_le_ambient (a : B) (n : ℕ) : ‖R.stage n a‖ ≤ ‖R.ambient a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := ContinuousLinearMap.le_opNorm (R.ambient a) (x : E)
  rw [R.ambient_apply hd a n x] at h
  exact h

theorem norm_ambient_eq (a : B) (n : ℕ) (hn : ‖R.stage n a‖ = ‖a‖) :
    ‖R.ambient a‖ = ‖a‖ :=
  (R.norm_ambient_le hd a).antisymm (hn ▸ R.norm_stage_le_ambient hd a n)

/-- The extension of every stage repetition is implemented by one algebra map.
In particular it takes polynomial evaluation and powers to the corresponding
ambient operations. -/
noncomputable def ambientAlg : B →ₐ[𝕜] (E →L[𝕜] E) where
  toFun := R.ambient
  map_one' := ext_on_stages K hK hd (fun n x => by
    rw [R.ambient_apply hd, map_one]
    rfl)
  map_zero' := ext_on_stages K hK hd (fun n x => by
    rw [R.ambient_apply hd, map_zero]
    rfl)
  map_add' a b := ext_on_stages K hK hd (fun n x => by
    rw [R.ambient_apply hd, map_add, add_apply, add_apply, R.ambient_apply hd, R.ambient_apply hd]
    rfl)
  map_mul' a b := ext_on_stages K hK hd (fun n x => by
    rw [R.ambient_apply hd, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      R.ambient_apply hd, R.ambient_apply hd])
  commutes' c := ext_on_stages K hK hd (fun n x => by
    rw [R.ambient_apply hd, AlgHom.commutes]
    rfl)

end Representation

section Successors

variable (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
variable (step : ∀ n, (K n →L[𝕜] K n) →ₐ[𝕜] (K (n + 1) →L[𝕜] K (n + 1)))

/-- Iterates the successor amplifications without changing stage zero. -/
def amplify : (n : ℕ) → (K 0 →L[𝕜] K 0) →ₐ[𝕜] (K n →L[𝕜] K n)
  | 0 => AlgHom.id _ _
  | n + 1 => (step n).comp (amplify n)

omit [CompleteSpace E] in
theorem amplify_compat
    (hstep : ∀ n (a : K n →L[𝕜] K n) (x : K n),
      step n a (Submodule.inclusion (hK (Nat.le_succ n)) x) =
        Submodule.inclusion (hK (Nat.le_succ n)) (a x))
    (a : K 0 →L[𝕜] K 0) (i j : ℕ) (h : i ≤ j) (x : K i) :
    amplify K step j a (Submodule.inclusion (hK h) x) =
      Submodule.inclusion (hK h) (amplify K step i a x) := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    change step j (amplify K step j a)
      (Submodule.inclusion (hK (Nat.le_succ j)) (Submodule.inclusion (hK hij) x)) =
      Submodule.inclusion (hK (Nat.le_succ j))
        (Submodule.inclusion (hK hij) (amplify K step i a x))
    rw [hstep, ih]

omit [CompleteSpace E] in
theorem norm_amplify_eq (hnorm : ∀ n (a : K n →L[𝕜] K n), ‖step n a‖ = ‖a‖)
    (a : K 0 →L[𝕜] K 0) (n : ℕ) : ‖amplify K step n a‖ = ‖a‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ‖step n (amplify K step n a)‖ = ‖a‖
    rw [hnorm, ih]

/-- Successor intertwiners and norm preservation suffice for the ambient representation. -/
def Representation.ofStep
    (hstep : ∀ n (a : K n →L[𝕜] K n) (x : K n),
      step n a (Submodule.inclusion (hK (Nat.le_succ n)) x) =
        Submodule.inclusion (hK (Nat.le_succ n)) (a x))
    (hnorm : ∀ n (a : K n →L[𝕜] K n), ‖step n a‖ = ‖a‖) :
    Representation K hK (K 0 →L[𝕜] K 0) where
  stage := amplify K step
  compat := amplify_compat K hK step hstep
  norm_le a n := (norm_amplify_eq K step hnorm a n).le

end Successors
end KomorebiLp.Ambient
