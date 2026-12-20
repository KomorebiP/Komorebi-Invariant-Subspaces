module
public import PhysicalTails
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
variable {H : ℕ}


def G (H : ℕ) (σ : ℕ → ℂ) := inv (basis H σ) * V H σ

def pivot (H : ℕ) (σ : ℕ → ℂ) : ℂ[X] :=
  inv (basis H σ) 0 0 + inv (basis H σ) 0 (Fin.last H)

abbrev scalar (H : ℕ) := Matrix.scalar (Fin (H+1)) (α := ℂ[X])

def strictPart (H : ℕ) (σ : ℕ → ℂ) := scalar H (pivot H σ) - G H σ

def den (H : ℕ) (σ : ℕ → ℂ) := pivot H σ ^ (H+1)

def numerator (H : ℕ) (σ : ℕ → ℂ) :=
  ∑ i ∈ Finset.range (H+1), (scalar H (pivot H σ))^i * strictPart H σ ^ (H-i)

theorem Gdiag (σ : ℕ → ℂ) (i : Fin (H+1)) : G H σ i i = pivot H σ := by
  have h (k : Fin (H+1)) :
      (J H ^ i.val * inv (basis H σ)) i k = inv (basis H σ) 0 k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [Jpow,Fin.val_zero,zero_add,ite_eq_left rfl,one_mul]
    · intro a _ ha
      have a0 : a.val ≠ 0 := fun e => ha (Fin.ext e)
      rw [Jpow,ite_eq_right (by omega),zero_mul]
  rw [G,transformed,h,h,pivot]

theorem den_zero (σ : ℕ → ℂ) (hh : 0 < H) : (den H σ).eval 0 = 1 := by
  have h := congrArg (reduce H) (inverse (basis_upper H σ)).1
  rw [map_mul,red_basis,one_mul,map_one] at h
  have ne : (0:Fin (H+1)) ≠ Fin.last H := by
    rw [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last]
    omega
  rw [den,eval_pow,pivot,eval_add,← red_apply,← red_apply,h,
    Matrix.one_apply,Matrix.one_apply,ite_eq_left rfl,ite_eq_right ne,add_zero,one_pow]

theorem below_diag (σ : ℕ → ℂ) (i j : Fin (H+1)) (h : i ≤ j) :
    strictPart H σ i j = 0 := by
  rw [strictPart,Matrix.sub_apply,scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
  rcases h.eq_or_lt with e|e
  · subst j;rw [ite_eq_left rfl,Gdiag,sub_self]
  · rw [ite_eq_right e.ne,G,lower σ i j e,sub_zero]

theorem strict_entry (σ : ℕ → ℂ) (n : ℕ) (i j : Fin (H+1)) (h : i.val < j.val+n) :
    (strictPart H σ ^ n) i j = 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero,Matrix.one_apply,ite_eq_right (by omega)]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : i ≤ k
    · rw [below_diag _ _ _ e,zero_mul]
    · rw [ih k (by omega),mul_zero]

theorem scaled_inverse (H : ℕ) (σ : ℕ → ℂ) :
    numerator H σ * G H σ = scalar H (den H σ) ∧
    G H σ * numerator H σ = scalar H (den H σ) := by
  have nilp : strictPart H σ ^ (H+1) = 0 :=
    Matrix.ext fun i j => strict_entry σ _ _ _ (by omega)
  have sub : scalar H (pivot H σ) - strictPart H σ = G H σ := sub_sub_cancel _ _
  have comm := Matrix.scalar_commute (pivot H σ) (Commute.all _) (strictPart H σ)
  change Commute (scalar H (pivot H σ)) (strictPart H σ) at comm
  have e := comm.geom_sum₂_mul (H+1)
  have f := comm.mul_geom_sum₂ (H+1)
  rw [den,map_pow]
  simp only [Nat.add_sub_cancel,nilp,sub_zero,sub] at e f
  exact ⟨e,f⟩

theorem numerator_lower (σ : ℕ → ℂ) (i j : Fin (H+1)) (h : i < j) :
    numerator H σ i j = 0 := by
  rw [numerator,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [← map_pow,scalar,Matrix.scalar_apply,Matrix.diagonal_mul,
    strict_entry σ _ _ _ (by omega),mul_zero]

def candidate (H : ℕ) (σ : ℕ → ℂ) := numerator H σ * inv (basis H σ)

theorem V_factor (H : ℕ) (σ : ℕ → ℂ) : V H σ = basis H σ * G H σ := by
  rw [G,← mul_assoc,(inverse (basis_upper H σ)).1,one_mul]

theorem V_inverse (H : ℕ) (σ : ℕ → ℂ) :
    candidate H σ * V H σ = scalar H (den H σ) ∧
    V H σ * candidate H σ = scalar H (den H σ) := by
  constructor
  · rw [candidate,mul_assoc]
    exact (scaled_inverse H σ).1
  · rw [candidate,V_factor,mul_assoc,← mul_assoc (G H σ),(scaled_inverse H σ).2,
      ← mul_assoc,scalar,← Matrix.scalar_comm _ (Commute.all _) _,mul_assoc,
      (inverse (basis_upper H σ)).1,mul_one]

def inverseSeries (p : ℂ[X]) (d : ℕ) := ∑ i ∈ Finset.range d, (1-p)^i

theorem series_exact {p : ℂ[X]} (hp : p.eval 0 = 1)
    {E : Type*} [Ring E] [Algebra ℂ E] (t : E) {d : ℕ} (ht : t^d = 0) :
    aeval t (inverseSeries p d * p) = 1 := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (show (1-p).coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_one,hp,sub_self])
  have h := geom_sum_mul (1-p) d
  rw [show 1-p-1 = -p by abel,mul_neg,neg_eq_iff_eq_neg,neg_sub] at h
  rw [inverseSeries,h,hu,mul_pow,map_sub,map_one,map_mul,map_pow,aeval_X,ht,zero_mul,sub_zero]

def back (H : ℕ) (σ : ℕ → ℂ) (d : ℕ) :=
  scalar H (inverseSeries (den H σ) d) * candidate H σ

theorem back_lower (σ : ℕ → ℂ) (d : ℕ) (i j : Fin (H+1)) (h : i < j) :
    (back H σ d * basis H σ) i j = 0 := by
  rw [back,candidate,mul_assoc,mul_assoc,(inverse (basis_upper H σ)).2,mul_one,
    scalar,Matrix.scalar_apply,Matrix.diagonal_mul,numerator_lower σ i j h,mul_zero]

variable {E : Type*} [Ring E] [Algebra ℂ E]

def substMatrix (H : ℕ) (t : E) : Square H →+* Matrix (Fin (H+1)) (Fin (H+1)) E :=
  RingHom.mapMatrix (aeval t).toRingHom

theorem subst_entry (t : E) (A : Square H) (i j) :
    substMatrix H t A i j = aeval t (A i j) := rfl

theorem subst_scalar (t : E) {p : ℂ[X]} (h : aeval t p = 1) :
    substMatrix H t (scalar H p) = 1 := by
  apply Matrix.ext
  intro i j
  rw [subst_entry,scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  split
  · exact h
  · exact map_zero _

theorem inverse_at (hh : 0 < H) (σ : ℕ → ℂ) (t : E) {d : ℕ} (ht : t^d = 0) :
    substMatrix H t (back H σ d) * substMatrix H t (V H σ) = 1 ∧
      substMatrix H t (V H σ) * substMatrix H t (back H σ d) = 1 := by
  have h := subst_scalar (H := H) t (series_exact (den_zero σ hh) t ht)
  rw [← map_mul,← map_mul]
  constructor
  · rw [back,mul_assoc,(V_inverse H σ).1,← map_mul]
    exact h
  · rw [back,← mul_assoc,scalar,← Matrix.scalar_comm _ (Commute.all _) _,mul_assoc,
      (V_inverse H σ).2,scalar,← map_mul]
    exact h

end Krylov
end TQ.Bands
end
