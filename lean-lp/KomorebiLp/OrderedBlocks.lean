import KomorebiLp.RealBlocks
import KomorebiLp.MultiplierProduct
import KomorebiLp.RootPairs
import KomorebiLp.Truncated
import Mathlib.Logic.Equiv.Fin.Basic

/-! Ordered real companion matrices and their characteristic factorization. -/

namespace KomorebiLp.OrderedBlocks

open Polynomial Matrix
open scoped BigOperators

inductive Block where
  | real (a : ℝ)
  | pair (a b : ℝ)

abbrev Block.size : Block → ℕ
  | .real _ => 1
  | .pair _ _ => 2

noncomputable def z (a b : ℝ) : ℂ := (a : ℂ) + Complex.I * (b : ℂ)

noncomputable def Block.roots : Block → Multiset ℂ
  | .real a => {(a : ℂ)}
  | .pair a b => z a b ::ₘ z a (-b) ::ₘ 0

theorem Block.card_roots (b : Block) : b.roots.card = b.size := by
  cases b <;> simp [Block.roots, Block.size]

noncomputable def Block.ofOrbit : RootPairs.OrbitBlock (starRingEnd ℂ : ℂ →+* ℂ) → Block
  | .fixed w _ => .real w.re
  | .pair w _ => .pair w.re w.im

theorem ofOrbit_roots (b : RootPairs.OrbitBlock (starRingEnd ℂ : ℂ →+* ℂ)) :
    (Block.ofOrbit b).roots = RootPairs.members b := by
  have hz (w : ℂ) : z w.re w.im = w := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im]
  cases b with
  | fixed w hw =>
    have him : w.im = 0 := by
      have h := congrArg Complex.im hw
      rw [Complex.conj_im] at h
      linarith
    have he : (w.re : ℂ) = w := by simpa [him, z] using hz w
    simp [Block.ofOrbit, Block.roots, RootPairs.members, he]
  | pair w _ =>
    have he : z w.re (-w.im) = (starRingEnd ℂ) w := by
      simpa only [Complex.conj_re, Complex.conj_im] using hz ((starRingEnd ℂ) w)
    simp [Block.ofOrbit, Block.roots, RootPairs.members, hz w, he]

abbrev size : List Block → ℕ
  | [] => 0
  | b :: bs => b.size + size bs

noncomputable def roots : List Block → Multiset ℂ
  | [] => 0
  | b :: bs => b.roots + roots bs

theorem card_roots (bs : List Block) : (roots bs).card = size bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [roots, size, b.card_roots, ih]

theorem roots_append (bs cs : List Block) : roots (bs ++ cs) = roots bs + roots cs := by
  induction bs with
  | nil => simp [roots]
  | cons b bs ih => simp [roots, ih, add_assoc]

theorem orbit_list_roots (bs : List (RootPairs.OrbitBlock (starRingEnd ℂ : ℂ →+* ℂ))) :
    roots (bs.map Block.ofOrbit) = RootPairs.collect bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [roots, RootPairs.collect, ofOrbit_roots, ih]

noncomputable def reciprocalProduct (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun w => 1 - C w * X).prod

theorem reciprocalProduct_add (s t : Multiset ℂ) :
    reciprocalProduct (s + t) = reciprocalProduct s * reciprocalProduct t := by
  simp [reciprocalProduct, Multiset.prod_add]

theorem reciprocalProduct_padding (m : ℕ) :
    reciprocalProduct (roots (List.replicate m (.real 0))) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, roots, reciprocalProduct_add, ih]
    simp [reciprocalProduct, Block.roots]

theorem size_append (bs cs : List Block) : size (bs ++ cs) = size bs + size cs := by
  induction bs with
  | nil => simp [size]
  | cons b bs ih => simp [size, ih, add_assoc]

theorem size_padding (m : ℕ) : size (List.replicate m (.real 0)) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, size, Block.size, ih, Nat.add_comm]

def withEndpoints (middle : List Block) : List Block := .real (-1) :: (middle ++ [.real 1])

theorem withEndpoints_size (middle : List Block) : size (withEndpoints middle) = size middle + 2 := by
  simp [withEndpoints, size, size_append, Block.size]
  omega

theorem exists_ordered_multipliers (d : ℕ) (hd : 0 < d) (τ : ℝ) (hτ : 0 < τ) :
    ∃ middle : List Block, 2 * d ≤ size middle ∧
      (∀ b ∈ middle, ∀ w ∈ b.roots, ‖w‖ ≤ τ) ∧
      (X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints middle)) - 1 := by
  obtain ⟨s, hs, hsmall, hdvd⟩ := MultiplierProduct.exists_multipliers τ hτ (d - 1)
  rw [show d - 1 + 1 = d by omega] at hdvd
  obtain ⟨bs, hbs⟩ := RootPairs.partition
    (f := (starRingEnd ℂ : ℂ →+* ℂ)) star_star s hs
  let padding := List.replicate (2 * d) (Block.real 0)
  let blocks := bs.map Block.ofOrbit
  have hroots : roots blocks = s := (orbit_list_roots bs).trans hbs
  use padding ++ blocks
  refine ⟨by simp [padding, size_append, size_padding], ?_, ?_⟩
  · intro b hb w hw
    rcases List.mem_append.mp hb with hp | hb
    · obtain rfl := List.eq_of_mem_replicate hp
      have : w = 0 := by simpa [Block.roots] using hw
      simpa [this] using hτ.le
    · have hsub : ∀ (cs : List Block) (b : Block), b ∈ cs → ∀ z ∈ b.roots, z ∈ roots cs := by
        intro cs b hb w hw
        induction cs with
        | nil => simp at hb
        | cons a cs ih =>
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Multiset.mem_add.mpr (Or.inl hw)
          · exact Multiset.mem_add.mpr (Or.inr (ih hb))
      exact hsmall _ (hroots ▸ hsub blocks b hb w hw)
  · rw [withEndpoints, roots, roots_append, roots_append, hroots]
    simp only [reciprocalProduct_add, reciprocalProduct_padding, padding, one_mul]
    convert hdvd using 1
    simp [reciprocalProduct, Block.roots, roots]
    ring

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def Block.matrix (r : ℝ →+* R) (x : R) (τ : ℝ) (b : Block) :
    Matrix (Fin b.size) (Fin b.size) R :=
  match b with
  | .real a => diagonal (fun _ : Fin 1 => r a * x)
  | .pair a b => RealBlocks.companion (r a) (r b) x (r τ⁻¹) (r τ)

theorem Block.charpoly_map_roots (r : ℝ →+* R) (f : R →+* S) (c : ℂ →+* S)
    (hcompat : ∀ a : ℝ, f (r a) = c (a : ℂ)) (x : R) (τ : ℝ) (hτ : τ ≠ 0) (b : Block) :
    (b.matrix r x τ).charpoly.map f =
      (b.roots.map fun w => X - C (c w * f x)).prod := by
  cases b with
  | real a =>
    change Polynomial.map f (diagonal (fun _ : Fin 1 => r a * x)).charpoly = _
    rw [Matrix.charpoly_diagonal]
    simp [Block.roots, hcompat]
  | pair a b =>
    have hu : r τ⁻¹ * r τ = 1 := by rw [← map_mul, inv_mul_cancel₀ hτ, map_one]
    have hI : C (c Complex.I) ^ 2 = (-1 : S[X]) := by
      rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
    change (RealBlocks.companion (r a) (r b) x (r τ⁻¹) (r τ)).charpoly.map f = _
    rw [RealBlocks.charpoly_companion _ _ _ _ _ hu]
    simp only [Block.roots, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, Polynomial.map_add, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow, hcompat]
    have hfactor := RealBlocks.conjugate_factor (C (c (a : ℂ) * f x))
      (C (c (b : ℂ) * f x)) X (C (c Complex.I)) hI
    simpa only [z, Complex.ofReal_neg, map_mul, map_add, map_neg, neg_mul, mul_neg,
      add_mul, mul_assoc, sub_eq_add_neg, mul_pow] using hfactor.symm

/-- A single connecting entry between consecutive companion blocks. -/
def bridge (τ : R) (m n : ℕ) : Matrix (Fin n) (Fin m) R :=
  fun i j => if i.val = 0 ∧ j.val + 1 = m then τ else 0

noncomputable def stack {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 (bridge τ m n) B)

theorem stack_charpoly {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) : (stack A B τ).charpoly = A.charpoly * B.charpoly := by
  rw [stack, Matrix.charpoly_reindex, RealBlocks.lower_block_charpoly]

noncomputable def matrix (r : ℝ →+* R) (x : R) (τ : ℝ) :
    (bs : List Block) → Matrix (Fin (size bs)) (Fin (size bs)) R
  | [] => 0
  | b :: bs => stack (b.matrix r x τ) (matrix r x τ bs) (r τ)

theorem charpoly_map_roots (r : ℝ →+* R) (f : R →+* S) (c : ℂ →+* S)
    (hcompat : ∀ a : ℝ, f (r a) = c (a : ℂ)) (x : R) (τ : ℝ) (hτ : τ ≠ 0) (bs : List Block) :
    (matrix r x τ bs).charpoly.map f = ((roots bs).map fun w => X - C (c w * f x)).prod := by
  induction bs with
  | nil =>
    change Polynomial.map f (0 : Matrix (Fin 0) (Fin 0) R).charpoly = _
    simp [roots]
  | cons b bs ih =>
    change Polynomial.map f (stack (b.matrix r x τ) (matrix r x τ bs) (r τ)).charpoly = _
    rw [stack_charpoly, Polynomial.map_mul, b.charpoly_map_roots r f c hcompat x τ hτ, ih]
    simp [roots, Multiset.prod_add]

end Ring

/-- The ordered real matrices are nilpotent over the truncated real coefficient ring. -/
theorem nilpotent_truncated (middle : List Block) (d : ℕ) (τ : ℝ) (hτ : τ ≠ 0)
    (hc : (X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints middle)) - 1) :
    matrix (Truncated.scalar ℝ d) (Truncated.root ℝ d) τ (withEndpoints middle) ^
      size (withEndpoints middle) = 0 := by
  let f := Truncated.extend Complex.ofRealHom d
  let c := Truncated.scalar ℂ d
  let ss := roots (withEndpoints middle)
  have hmap := Polynomial.map_dvd c hc
  change Polynomial.map c ((X : ℂ[X]) ^ d) ∣ Polynomial.map c (reciprocalProduct ss - 1) at hmap
  have hp : Polynomial.map c (reciprocalProduct ss) =
      ((ss.map c).map fun w => 1 - C w * X).prod := by
    change Polynomial.mapRingHom c ((ss.map (fun w => 1 - C w * X)).prod) = _
    rw [← Multiset.prod_hom', Multiset.map_map]
    apply congrArg Multiset.prod
    congr 1
    funext w
    change Polynomial.map c (1 - C w * X) = 1 - C (c w) * X
    simp
  have hdiv : (X : (Truncated.RingAt ℂ d)[X]) ^ d ∣
      ((ss.map c).map fun w => 1 - C w * X).prod - 1 := by
    simpa only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one, hp] using hmap
  have hy := RealBlocks.pow_eq_zero_of_mapped_multiplier_product f
    (Truncated.extend_injective Complex.ofRealHom Complex.ofReal_injective d)
    (matrix (Truncated.scalar ℝ d) (Truncated.root ℝ d) τ (withEndpoints middle)) (ss.map c)
    (Truncated.root ℂ d) d (Truncated.root_pow ℂ d) hdiv (by
      rw [charpoly_map_roots _ f c (fun a => Truncated.extend_scalar Complex.ofRealHom d a) _ _ hτ]
      simp [f, ss, Multiset.map_map])
  simpa only [Multiset.card_map, ss, card_roots] using hy

end KomorebiLp.OrderedBlocks
