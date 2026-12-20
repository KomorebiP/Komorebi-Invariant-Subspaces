module
public import CellOrder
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


namespace Budget.Cells

/-- Scale the point instead of the endpoints. This is the half-open
dyadic interval [j/2ⁿ,(j+1)/2ⁿ). -/
def cell (n j : ℕ) : Set ℝ := {x | (j:ℝ) ≤ 2^n*x ∧ 2^n*x < (j:ℝ)+1}

theorem distinct {n i j : ℕ} {x : ℝ} (hi : x ∈ cell n i) (hj : x ∈ cell n j) :
    i = j := by
  change (i:ℝ) ≤ 2^n*x ∧ _ at hi
  change (j:ℝ) ≤ 2^n*x ∧ _ at hj
  have a : i < j+1 := by exact_mod_cast hi.1.trans_lt hj.2
  have b : j < i+1 := by exact_mod_cast hj.1.trans_lt hi.2
  omega

theorem bisect (n j : ℕ) :
    cell n j = cell (n+1) (2*j) ∪ cell (n+1) (2*j+1) := by
  ext x
  simp only [cell,Set.mem_union,Set.mem_ofPred_eq,pow_succ,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  constructor
  · intro h
    by_cases e : 2^n*2*x < 2*(j:ℝ)+1
    · left;constructor <;> linarith
    · right;constructor <;> linarith
  · rintro (h|h) <;> constructor <;> linarith

theorem initial_segment (n m : ℕ) :
    (⋃ j < m, cell n j) = Set.Ico 0 ((m:ℝ) / 2^n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (⋃ j < m+1, cell n j) = (⋃ j < m, cell n j) ∪ cell n m by
      ext x
      simp only [Set.mem_iUnion,Set.mem_union]
      constructor
      · rintro ⟨j,hj,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|rfl
        · exact Or.inl ⟨j,e,h⟩
        · exact Or.inr h
      · rintro (⟨j,hj,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨m,by omega,h⟩,ih]
    ext x
    have h : (0:ℝ) < 2^n := by positivity
    simp only [Set.mem_Ico,Set.mem_union,cell,Set.mem_ofPred_eq,Nat.cast_succ,lt_div_iff₀ h,
      mul_comm x ((2:ℝ)^n)]
    have a : 0 ≤ x ↔ 0 ≤ 2^n*x := (mul_nonneg_iff_of_pos_left h).symm
    rw [a]
    constructor
    · rintro (g|g) <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    · rintro ⟨g,h'⟩
      rcases lt_or_ge (2^n*x) m with e|e
      · exact Or.inl ⟨g,e⟩
      · exact Or.inr ⟨e,h'⟩

variable {Ω : ℂ → ℂ} {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def tile (n i : ℕ) := cell n (label r p n i)

theorem tile_split (n : ℕ) {i : ℕ} (hi : i < widthAt r p n) :
    tile r p n i = tile r p (n+1) i ∪ tile r p (n+1) (offset r p n + i) := by
  unfold tile
  rw [bisect n,label_succ,even_slot _ _ hi,odd_slot _ (offset_le r p n).1 hi]

theorem partition (n : ℕ) :
    (⋃ i < widthAt r p n, tile r p n i) = Set.Ico 0 ((widthAt r p n:ℝ) / 2^n) := by
  rw [← initial_segment]
  have e := order r p n
  ext x
  simp only [Set.mem_iUnion,tile]
  constructor
  · rintro ⟨i,hi,hm⟩
    exact ⟨_,e.1 i hi,hm⟩
  · rintro ⟨i,hi,hm⟩
    obtain ⟨j,hj,rfl⟩ := e.cover hi
    exact ⟨j,hj,hm⟩

theorem growth (n : ℕ) : 3^n ≤ widthAt r p n := by
  induction n with
  | zero => exact (p 0).link.c.pos
  | succ n h =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 3 h).trans (cuts_grow r p n)

theorem exhaust {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ n in atTop, ∃! i, i < widthAt r p n ∧ x ∈ tile r p n i := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 3/2)).eventually (eventually_gt_atTop x)] with n hn
  have hi : x ∈ Set.Ico 0 ((widthAt r p n:ℝ)/2^n) := by
    rw [div_pow] at hn
    exact ⟨hx,hn.trans_le (div_le_div_of_nonneg_right
      (by exact_mod_cast growth r p n) (by positivity))⟩
  rw [← partition r p n] at hi
  obtain ⟨i,hx'⟩ := Set.mem_iUnion.mp hi
  have he := Set.mem_iUnion.mp hx'
  obtain ⟨h₁,h₂⟩ := he
  exact ⟨i,⟨h₁,h₂⟩,fun j hj => (order r p n).2 j hj.1 i h₁ (distinct hj.2 h₂)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
