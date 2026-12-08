import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Truncate the scalar coefficient ring before evaluating at the old block. -/

namespace KomorebiLp.Truncated

open Polynomial

variable (K : Type*) [CommRing K]

abbrev RingAt (d : ℕ) := AdjoinRoot ((X : K[X]) ^ d)

noncomputable def scalar (d : ℕ) : K →+* RingAt K d := AdjoinRoot.of _

noncomputable def root (d : ℕ) : RingAt K d := AdjoinRoot.root _

theorem root_pow (d : ℕ) : root K d ^ d = 0 := by
  rw [root, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

variable {K} {L : Type*} [CommRing L]

noncomputable def extend (f : K →+* L) (d : ℕ) : RingAt K d →+* RingAt L d :=
  AdjoinRoot.map f _ _ (by simp)

@[simp] theorem extend_scalar (f : K →+* L) (d : ℕ) (a : K) :
    extend f d (scalar K d a) = scalar L d (f a) := AdjoinRoot.map_of _ _ _ _ _

@[simp] theorem extend_root (f : K →+* L) (d : ℕ) :
    extend f d (root K d) = root L d := AdjoinRoot.map_root _ _ _ _

theorem extend_mk (f : K →+* L) (d : ℕ) (p : K[X]) :
    extend f d (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map f) := by
  unfold extend AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

theorem extend_injective (f : K →+* L) (hf : Function.Injective f) (d : ℕ) :
    Function.Injective (extend f d) := by
  intro a b h
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [extend_mk, extend_mk, AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub] at h
  apply AdjoinRoot.mk_eq_mk.mpr
  apply (Polynomial.map_dvd_map f hf ((monic_X : Monic (X : K[X])).pow d)).mp
  simpa only [Polynomial.map_pow, Polynomial.map_X] using h

variable {A : Type*} [Ring A] [Algebra K A]

/-- Evaluate in an arbitrary algebra using the nilpotence of the old operator. -/
noncomputable def evaluate {d : ℕ} (t : A) (ht : t ^ d = 0) : RingAt K d →+* A :=
  Ideal.Quotient.lift _ (Polynomial.aeval t).toRingHom fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [ht]

@[simp] theorem evaluate_scalar {d : ℕ} (t : A) (ht : t ^ d = 0) (a : K) :
    evaluate t ht (scalar K d a) = algebraMap K A a := Polynomial.aeval_C t a

@[simp] theorem evaluate_root {d : ℕ} (t : A) (ht : t ^ d = 0) :
    evaluate (K := K) t ht (root K d) = t := Polynomial.aeval_X t

end KomorebiLp.Truncated
