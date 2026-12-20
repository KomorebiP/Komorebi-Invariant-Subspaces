module
public import Gauge
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Pairing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ} {T : Op E} {R : Op F}

/-- An algebraic separation test with a required positive power of the operator. -/
def Separates (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (T : Op E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ y : F, y ≠ 0 → ∃ p : ℂ[X], 0 < (B (orbitMap T (T x) p) y).re

def WeakTails (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (T : Op E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ k : ℕ,
    DenseRange (X := WeakBilin B) (fun p => (orbitMap T ((T^k) x) p : WeakBilin B))

def NormTails (T : Op E) : Prop :=
  ∀ x : E, x ≠ 0 → ∀ k : ℕ, DenseRange (orbitMap T ((T^k) x))

theorem finite_match {P : Type*} [AddCommGroup P] [Module ℂ P] (A : P →ₗ[ℂ] E)
    (h : ∀ y : F, y ≠ 0 → ∃ p, B (A p) y ≠ 0)
    (v : E) {I : Type*} [Fintype I] (u : I → F) :
    ∃ p, ∀ i, B (A p) (u i) = B v (u i) := by
  classical
  let L : E →ₗ[ℂ] I → ℂ := LinearMap.pi (fun i => B.flip (u i))
  suffices hv : L v ∈ LinearMap.range (L.comp A) by
    obtain ⟨p,hp⟩ := hv
    exact ⟨p,fun i => congrFun hp i⟩
  by_contra hv
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hv
  let y := ∑ i, f (Pi.single i (1:ℂ)) • u i
  have eq (z : E) : f (L z) = B z y := by
    calc
      _ = f (∑ i, Pi.single i (L z i)) := congrArg f (Finset.univ_sum_single (L z)).symm
      _ = _ := by
        unfold y
        rw [map_sum,map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show Pi.single i (L z i) = (L z i) • (Pi.single i 1 : I → ℂ) by
          rw [← Pi.single_smul,smul_eq_mul,mul_one],map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
        rfl
  have hy : y ≠ 0 := by
    intro he
    exact hf (by rw [eq,he,map_zero])
  obtain ⟨p,hp⟩ := h y hy
  exact hp ((eq _).symm.trans (show f (L (A p)) = 0 from hker ⟨p,rfl⟩))

theorem weak_dense {P : Type*} [AddCommGroup P] [Module ℂ P] (A : P →ₗ[ℂ] E)
    (h : ∀ y : F, y ≠ 0 → ∃ p, B (A p) y ≠ 0) :
    DenseRange (X := WeakBilin B) (fun p => (A p : WeakBilin B)) := by
  classical
  intro v
  apply _root_.mem_closure_iff.mpr
  intro U hu hv
  let eval : WeakBilin B → F → ℂ := fun x y => B x y
  obtain ⟨V,hV,rfl⟩ := (isOpen_induced_iff (f := eval)).mp hu
  obtain ⟨I,u,hi,sub⟩ := isOpen_pi_iff.mp hV (eval v) hv
  obtain ⟨p,hp⟩ := finite_match A h v (fun i : ↥I => i.val)
  refine ⟨A p,sub ?_,p,rfl⟩
  intro i hm
  change B (A p) i ∈ u i
  rw [show B (A p) i = B v i from hp ⟨i,hm⟩]
  exact (hi i hm).2

theorem Separates.injective [Nontrivial F] (h : Separates B T) : Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨y,hy⟩ := exists_ne (0:F)
  obtain ⟨p,hp⟩ := h x hn y hy
  change 0 < (B ((Polynomial.aeval T p) (T x)) y).re at hp
  simp [hx] at hp

theorem power_ne (hi : Function.Injective T) (x : E) (hx : x ≠ 0) (k : ℕ) :
    (T^k) x ≠ 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact fun he => ih (hi (he.trans (map_zero T).symm))

theorem Separates.weak [Nontrivial F] (h : Separates B T) : WeakTails B T := by
  intro x hx k
  apply weak_dense (B := B) (orbitMap T ((T^k) x))
  intro y hy
  obtain ⟨p,hp⟩ := h _ (power_ne h.injective x hx k) y hy
  refine ⟨p * Polynomial.X,?_⟩
  change B ((Polynomial.aeval T _) _) _ ≠ _
  rw [map_mul,Polynomial.aeval_X,mul_apply_eq_comp]
  intro zero
  change 0 < (B ((Polynomial.aeval T p) (T ((T^k) x))) y).re at hp
  rw [zero] at hp
  exact lt_irrefl _ hp

/-- Full-dual representation is needed only to deduce norm density. -/
theorem Separates.norm [Nontrivial F] (h : Separates B T)
    (full : ∀ φ : E →L[ℂ] ℂ, ∃ y, ∀ x, φ x = B x y) :
    NoInvariant T ∧ NormTails T := by
  have hn : NoInvariant T := by
    apply noInvariant_of_separates
    intro x φ hx hf
    obtain ⟨y,hy⟩ := full φ
    have ne : y ≠ 0 := by
      intro e
      apply hf
      ext z
      rw [hy,e,map_zero,zero_apply]
    obtain ⟨p,hp⟩ := h x hx y ne
    refine ⟨p * Polynomial.X,?_⟩
    rw [map_mul,Polynomial.aeval_X,mul_apply_eq_comp,hy]
    exact hp
  exact ⟨hn,fun x hx k => dense_orbit_of_noInvariant T hn _ (power_ne h.injective x hx k)⟩

theorem polynomial (adj : ∀ x y, B (T x) y = B x (R y)) (p : ℂ[X]) (x : E) (y : F) :
    B (orbitMap T x p) y = B x (orbitMap R y p) := by
  have ha (n : ℕ) (v : F) : B ((T^n) x) v = B x ((R^n) v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,adj,ih,pow_succ,mul_apply_eq_comp]
  change B ((Polynomial.aeval T p) x) y = B x ((Polynomial.aeval R p) y)
  rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,sum_apply,sum_apply,
    map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply,smul_apply,map_smul,map_smul,LinearMap.smul_apply,ha]

theorem Separates.transpose (h : Separates B T)
    (adj : ∀ x y, B (T x) y = B x (R y)) : Separates B.flip R := by
  intro y hy x hx
  obtain ⟨p,hp⟩ := h x hx y hy
  rw [polynomial adj,adj] at hp
  refine ⟨p,?_⟩
  have commute : R * Polynomial.aeval R p = Polynomial.aeval R p * R := by
    simpa only [map_mul,Polynomial.aeval_X] using
      congrArg (Polynomial.aeval R) (mul_comm Polynomial.X p)
  change 0 < (B x ((Polynomial.aeval R p) (R y))).re
  rw [← mul_apply_eq_comp,← commute,mul_apply_eq_comp]
  exact hp

/-- From a single family of cut estimates, both orbit assertions follow.
The adjoint relation may also be verified at the cut level. -/
theorem from_tests [Nontrivial E] [Nontrivial F] {A : ℕ → Op E} {C : ℕ → Op F}
    (ha : Tendsto A atTop (𝓝 T)) (hc : Tendsto C atTop (𝓝 R))
    (adj : ∀ n x y, B (A n x) y = B x (C n y))
    (left : ∀ y, Continuous (B.flip y)) (right : ∀ x, Continuous (B x))
    (tests : ∀ x : E, x ≠ 0 → ∀ y : F, y ≠ 0 →
      Nonempty (CutTest A x ⟨B.flip y,left y⟩)) :
    Function.Injective T ∧ Function.Injective R ∧ WeakTails B T ∧ WeakTails B.flip R ∧
      ((∀ φ : E →L[ℂ] ℂ, ∃ y, ∀ x, φ x = B x y) → NoInvariant T ∧ NormTails T) ∧
      ((∀ ψ : F →L[ℂ] ℂ, ∃ x, ∀ y, ψ y = B x y) → NoInvariant R ∧ NormTails R) := by
  have h : Separates B T := by
    intro x hx y hy
    obtain ⟨test⟩ := tests x hx y hy
    obtain ⟨d⟩ := cut_test_limit ha test
    exact d.positive
  have ht : Separates B.flip R := by
    apply h.transpose
    intro x y
    have hl : Tendsto (fun n => B (A n x) y) atTop (𝓝 (B (T x) y)) :=
      (left y).continuousAt.tendsto.comp ((ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.tendsto.comp ha)
    have hr : Tendsto (fun n => B x (C n y)) atTop (𝓝 (B x (R y))) :=
      (right x).continuousAt.tendsto.comp ((ContinuousLinearMap.apply ℂ F y).continuous.continuousAt.tendsto.comp hc)
    exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall (fun n => adj n x y))) hr
  exact ⟨h.injective,ht.injective,h.weak,ht.weak,h.norm,ht.norm⟩

structure Bounded (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) : Prop where
  left : ∀ y, Continuous (B.flip y)
  right : ∀ x, Continuous (B x)

def Bounded.row (d : Bounded B) (y : F) : E →L[ℂ] ℂ := ⟨B.flip y,d.left y⟩

theorem Bounded.flip (d : Bounded B) : Bounded B.flip := ⟨d.right,d.left⟩

def Adjoint (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (T : Op E) (R : Op F) :=
  ∀ x y, B (T x) y = B x (R y)

theorem Adjoint.mul {U : Op E} {V : Op F} (h : Adjoint B T R) (h' : Adjoint B U V) :
    Adjoint B (T*U) (V*R) := fun _ _ => (h _ _).trans (h' _ _)

theorem undo {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (U : (Op D)ˣ) (x : D) : (U : Op D) ((↑U⁻¹ : Op D) x) = x := by
  change ((U : Op D) * ↑U⁻¹) x = _
  rw [Units.mul_inv];rfl

theorem back {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (U : (Op D)ˣ) (x : D) : (↑U⁻¹ : Op D) ((U : Op D) x) = x :=
  undo U⁻¹ x

theorem Adjoint.inv {U : (Op E)ˣ} {V : (Op F)ˣ} (h : Adjoint B U V) :
    Adjoint B ↑U⁻¹ ↑V⁻¹ := by
  intro x y
  have e := h ((↑U⁻¹ : Op E) x) ((↑V⁻¹ : Op F) y)
  rw [undo,undo] at e
  exact e.symm

theorem move (d : Bounded B) (x z : E) (h : F) (hx : B x h ≠ 0) (hz : B z h ≠ 0) :
    ∃ (U : (Op E)ˣ) (V : (Op F)ˣ), Adjoint B U V ∧ (U : Op E) x = z ∧
      ∀ y, B x y = B z y → (V : Op F) y = y := by
  let r := (B x h)⁻¹
  let P : Op E := 1 - r • (d.row h).smulRight (x-z)
  let Q : Op F := 1 - r • (d.flip.row (x-z)).smulRight h
  have ne : r * B (x-z) h ≠ 1 := by
    rw [map_sub,LinearMap.sub_apply]
    dsimp [r]
    intro e
    field_simp at e
    exact hz (by linear_combination -e)
  have hp : IsUnit P := (rank_one_unit _ _ _).mpr ne
  have hq : IsUnit Q := (rank_one_unit _ _ _).mpr ne
  refine ⟨hp.unit,hq.unit,?_,?_,?_⟩
  · intro v y
    change B (v - r • (B v h • (x-z))) y = B v (y - r • (B (x-z) y • h))
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  · change x - r • (B x h • (x-z)) = z
    rw [smul_smul,show r * B x h = 1 from inv_mul_cancel₀ hx,one_smul,sub_sub_cancel]
  · intro y he
    change y - r • (B (x-z) y • h) = y
    rw [map_sub,LinearMap.sub_apply,he,sub_self,zero_smul,smul_zero,sub_zero]

/-- Align the factors by two changes of variables with integral transposes. -/
theorem align (d : Bounded B) (x e : E) (a g : F) (pair : B x a = B e g)
    (hx : ∃ h, B x h ≠ 0) (he : ∃ h, B e h ≠ 0)
    (ha : ∃ v, B v a ≠ 0) (hg : ∃ v, B v g ≠ 0) :
    ∃ (U : (Op E)ˣ) (V : (Op F)ˣ), Adjoint B U V ∧ (U : Op E) x = e ∧
      (V : Op F) g = a := by
  obtain ⟨h,h₁,h₂⟩ := avoid_two (B x) (B e) hx he
  obtain ⟨U,V,had,hu,_⟩ := move d x e h h₁ h₂
  have hv : ∃ v, B v ((V : Op F) g) ≠ 0 := by
    obtain ⟨v,hv⟩ := hg
    exact ⟨(↑U⁻¹ : Op E) v,by rw [← had _ _,undo];exact hv⟩
  obtain ⟨v,h₃,h₄⟩ := avoid_two (B.flip ((V : Op F) g)) (B.flip a) hv ha
  obtain ⟨P,Q,had',hp,hq⟩ := move d.flip ((V : Op F) g) a v h₃ h₄
  have fix : (Q : Op E) x = x := hq _ (by
    change B x ((V : Op F) g) = B x a
    rw [← had _ _,hu,pair])
  refine ⟨U*Q,P*V,had.mul (show Adjoint B Q P from fun u y => (had' y u).symm),?_,hp⟩
  change (U : Op E) ((Q : Op E) x) = e
  rw [fix,hu]

theorem Separates.transport (h : Separates B T) {U : (Op E)ˣ} {V : (Op F)ˣ}
    (had : Adjoint B U V) : Separates B ((U : Op E)*T*↑U⁻¹) := by
  intro x hx y hy
  let W := (U : Op E)*T*↑U⁻¹
  let z := (↑U⁻¹ : Op E) x
  have hz : z ≠ 0 := fun e => hx (by rw [← undo U x]; exact (congrArg (U : Op E) e).trans (map_zero _))
  have hv : (V : Op F) y ≠ 0 := fun e => hy (by rw [← back V y,e,map_zero])
  obtain ⟨p,hp⟩ := h z hz _ hv
  have eq : orbitMap W (W x) p = (U : Op E) (orbitMap T (T z) p) := by
    change (Polynomial.aeval W p) (W x) = (U : Op E) ((Polynomial.aeval T p) (T z))
    rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,sum_apply,sum_apply,map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [smul_apply,smul_apply,map_smul,show W^n = _ from U.conj_pow T n]
    change _ • (U : Op E) ((T^n) ((↑U⁻¹ : Op E) ((U : Op E) (T z)))) = _
    rw [back]
  refine ⟨p,?_⟩
  change 0 < (B (orbitMap W (W x) p) y).re
  rw [eq,had _ _]
  exact hp

end Pairing
end TQ
end
