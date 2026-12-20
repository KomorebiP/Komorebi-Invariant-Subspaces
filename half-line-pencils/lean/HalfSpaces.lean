module
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
@[expose] public section

noncomputable section
namespace TQ
set_option maxHeartbeats 900000
variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem independent_by_rows {ι V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (v : ι → V) (f : ι → V →ₗ[𝕜] 𝕜)
    (hd : ∀ i, f i (v i) ≠ 0) (ho : ∀ i j, i ≠ j → f i (v j) = 0) :
    LinearIndependent 𝕜 v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g he i hi
  have h := congrArg (f i) he
  rw [map_sum, map_zero,Finset.sum_eq_single_of_mem i hi] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hd i)
  · intro j _ hj
    rw [map_smul,ho i j hj.symm,smul_zero]

/-- The common zero set of all rows at omitted indices. -/
def cutSpace (f : ℕ → E →L[𝕜] 𝕜) (I : Set ℕ) : Submodule 𝕜 E where
  carrier := {y | ∀ n, n ∉ I → f n y = 0}
  zero_mem' := fun n _ => map_zero _
  add_mem' := by
    intro x y hx hy n hn
    rw [map_add,hx n hn,hy n hn,add_zero]
  smul_mem' := by
    intro c x hx n hn
    rw [map_smul,hx n hn,smul_zero]

theorem cutSpace_properties (f : ℕ → E →L[𝕜] 𝕜) (v : ℕ → E)
    (hd : ∀ i, f i (v i) ≠ 0) (ho : ∀ i j, i ≠ j → f i (v j) = 0) :
    (∀ I J, cutSpace f I ≤ cutSpace f J ↔ I ⊆ J) ∧
    ∀ I : Set ℕ, IsClosed (cutSpace f I : Set E) ∧
    (∃ u : I → cutSpace f I, LinearIndependent 𝕜 u) ∧
    LinearIndependent 𝕜 (fun i : ↥(Iᶜ : Set ℕ) => (cutSpace f I).mkQ (v i.val)) := by
  have mem (i : ℕ) (I : Set ℕ) (hi : i ∈ I) : v i ∈ cutSpace f I := by
    intro j hj
    exact ho j i (by rintro rfl; exact hj hi)
  constructor
  · intro I J
    constructor
    · intro h i hi
      by_contra hn
      exact hd i (h (mem i I hi) i hn)
    · intro h y hy n hn
      exact hy n (fun hi => hn (h hi))
  intro I
  let M := cutSpace f I
  refine ⟨?_,?_,?_⟩
  · change IsClosed {y : E | ∀ n, n ∉ I → f n y = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun n => isClosed_iInter (fun _ =>
      isClosed_eq (f n).continuous continuous_const))
  · let u : I → M := fun i => ⟨v i.val,mem i.val I i.property⟩
    refine ⟨u, independent_by_rows u
      (fun i => (f i.val).toLinearMap.comp M.subtype) (fun i => hd i.val) ?_⟩
    exact fun i j h => ho i.val j.val (fun h' => h (Subtype.ext h'))
  · let r := fun i : ↥(Iᶜ : Set ℕ) => M.liftQ (f i.val).toLinearMap
      (by intro y hy; exact hy i.val i.property)
    apply independent_by_rows _ r
    · exact fun i => hd i.val
    · exact fun i j h => ho i.val j.val (fun h' => h (Subtype.ext h'))

/-- Resolvent identities and the scalar simple-root criterion produce a family
of closed hyperinvariant subspaces. Both dimension witnesses use the same vectors. -/
theorem spectral_cuts (A : E →L[𝕜] E) (x : E) (φ : E →L[𝕜] 𝕜) (s : 𝕜)
    (w : ℕ → 𝕜) (hw : Function.Injective w) (R : ℕ → E →L[𝕜] E)
    (hl : ∀ n y, w n • R n y - A (R n y) = y)
    (hr : ∀ n y, R n (w n • y - A y) = y)
    (root : ∀ n, s * φ (R n x) = 1)
    (simple : ∀ n, φ (R n (R n x)) ≠ 0) :
    let B := A + s • φ.smulRight x
    let M := cutSpace (fun n => φ.comp (R n))
    (∀ I J, M I ≤ M J ↔ I ⊆ J) ∧
    ∀ I : Set ℕ, IsClosed (M I : Set E) ∧
      (∀ C : E →L[𝕜] E, Commute C B → ∀ y ∈ M I, C y ∈ M I) ∧
      (∃ u : I → M I, LinearIndependent 𝕜 u) ∧
      LinearIndependent 𝕜 (fun i : ↥(Iᶜ : Set ℕ) => (M I).mkQ (R i.val x)) := by
  let B := A + s • φ.smulRight x
  let f := fun n => φ.comp (R n)
  have act (n : ℕ) (y : E) : w n • y - B y =
      (w n • y - A y) - (s * φ y) • x := by
    change w n • y - (A y + s • (φ y • x)) = _
    rw [smul_smul,sub_add_eq_sub_sub]
  have van (n : ℕ) (y : E) : f n (w n • y - B y) = 0 := by
    change φ (R n (w n • y - B y)) = 0
    rw [act,map_sub,hr,map_smul,map_sub,map_smul,smul_eq_mul,
      mul_comm s (φ y),mul_assoc,root,mul_one,sub_self]
  have eig (j : ℕ) : B (R j x) = w j • R j x := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [act,hl,root,one_smul,sub_self]
  have off (i j : ℕ) (h : i ≠ j) : f i (R j x) = 0 := by
    have e := van i (R j x)
    rw [eig,← sub_smul,map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun he => h (hw he)))
  obtain ⟨ord,props⟩ := cutSpace_properties f (fun j => R j x) simple off
  refine ⟨ord,fun I => ⟨(props I).1,?_,(props I).2⟩⟩
  intro C comm y hy n hn
  have h : φ (R n y) = 0 := hy n hn
  have rep : w n • R n y - B (R n y) = y := by
    rw [act,hl,h,mul_zero,zero_smul,sub_zero]
  have hc : C (B (R n y)) = B (C (R n y)) :=
    congrArg (fun L : E →L[𝕜] E => L (R n y)) comm.eq
  have rr := congrArg C rep
  rw [map_sub,map_smul,hc] at rr
  change f n (C y) = 0
  rw [← rr]
  exact van n _
end TQ
end
