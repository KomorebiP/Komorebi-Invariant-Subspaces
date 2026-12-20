module
public import SeparationStep
public import Splitting
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}


namespace Budget

def lowerLevel (n : ℕ) : ℝ := 1 / (n+1:ℝ)
def upperLevel (n : ℕ) : ℝ := 2^(2*(n+1))

theorem positive_lower (n : ℕ) : 0 < lowerLevel n := by unfold lowerLevel;positivity
theorem positive_upper (n : ℕ) : 0 < upperLevel n := by unfold upperLevel;positivity

/-- The margin stored at stage n is the minimum of one and all
margins through that stage. The charge applies to the next step. -/
def charge (n : ℕ) (a : ℝ) := (1/4:ℝ)^n * (a/256)

theorem positive_charge (n : ℕ) {a : ℝ} (h : 0 < a) : 0 < charge n a := by
  unfold charge
  positivity

open scoped Classical in
def root (q : ℂ[X]) : ℂ[X] := if h : X^2 ∣ q then Classical.choose h else 0

theorem times_root {q : ℂ[X]} (h : X^2 ∣ q) : X^2 * root q = q := by
  rw [root,dite_eq_left h]
  exact (Classical.choose_spec h).symm

def extend (F R : Finset ℂ[X]) (d : ℕ) (z : ℂ) : Finset ℂ[X] := by
  classical
  exact F ∪ R ∪ (F ×ˢ F).image fun x => Splitting.test (root x.1) (root x.2) d z

theorem extend_spec (F R : Finset ℂ[X]) (d : ℕ) (z : ℂ) :
    F ⊆ extend F R d z ∧ R ⊆ extend F R d z ∧
    ∀ p ∈ F, ∀ q ∈ F, Splitting.test (root p) (root q) d z ∈ extend F R d z := by
  classical
  unfold extend
  exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h),
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h),
    fun p hp q hq => Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩)⟩

theorem extend_dvd {F R : Finset ℂ[X]} {d : ℕ} (hd : 2 ≤ d) (z : ℂ)
    (hF : ∀ q ∈ F, X^2 ∣ q) (hR : ∀ q ∈ R, X^d ∣ q) :
    ∀ q ∈ extend F R d z, X^2 ∣ q := by
  classical
  intro q hq
  rw [extend,Finset.mem_union,Finset.mem_union,Finset.mem_image] at hq
  rcases hq with (g|g)|⟨i,_,rfl⟩
  · exact hF _ g
  · exact (pow_dvd_pow X hd).trans (hR _ g)
  · exact Splitting.divisible _ _ (by omega) _

/-- Simultaneous restrictions for ordinary polynomial transport and
the split polynomials. They are fixed before selecting the old cut. -/
def Adequate (F : Finset ℂ[X]) (M θ ξ : ℝ) :=
  0 < ξ ∧ ξ < θ ∧ ξ ≤ 1 ∧
  (∀ p ∈ F, Splitting.size p (M+1) * ξ < θ) ∧
  ∀ p ∈ F, ∀ q ∈ F, ξ ≤ Splitting.delta (root p) (root q) M θ

theorem finite_floor {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    (h : ∀ i, 0 < f i) : ∃ b : ℝ, 0 < b ∧ ∀ i ∈ F, b ≤ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb,le⟩ := ih
    refine ⟨min b (f a),lt_min hb (h a),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (le _ hs)

theorem allowance (F : Finset ℂ[X]) (M : ℝ) {θ : ℝ} (ht : 0 < θ) :
    ∃ ξ, Adequate F M θ ξ := by
  obtain ⟨a,ha,sa⟩ := finite_floor F (fun p => θ/(|Splitting.size p (M+1)|+1))
    (by intro i;positivity)
  obtain ⟨b,hb,sb⟩ := finite_floor (F ×ˢ F)
    (fun x => Splitting.delta (root x.1) (root x.2) M θ) (fun _ => Splitting.small _ _ ht)
  obtain ⟨ξ,hξ,e⟩ := exists_between (show 0 < min (min θ 1) (min a b) by positivity)
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp e
  obtain ⟨e₃,e₄⟩ := lt_min_iff.mp e₂
  refine ⟨ξ,hξ,(lt_min_iff.mp e₁).1,(lt_min_iff.mp e₁).2.le,?_,?_⟩
  · intro p hp
    have le := (lt_div_iff₀ (by positivity : 0 < |Splitting.size p (M+1)|+1)).mp
      (e₃.trans_le (sa p hp))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Splitting.size p (M+1))) hξ.le]
  · exact fun p hp q hq => e₄.le.trans (sb (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩))

end Budget

end Block
end Krylov
end TQ.Bands
end
