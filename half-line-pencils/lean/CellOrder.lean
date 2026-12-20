module
public import MomentMatching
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
namespace Cells

def Order (m : ℕ) (f : ℕ → ℕ) :=
  (∀ i < m, f i < m) ∧ ∀ i < m, ∀ j < m, f i = f j → i = j

variable {m b l : ℕ} {f : ℕ → ℕ}

theorem Order.cover (h : Order m f) {k : ℕ} (hk : k < m) : ∃ i < m, f i = k := by
  let g : Fin m → Fin m := fun i => ⟨f i.val,h.1 _ i.isLt⟩
  have inj : Function.Injective g := by
    intro i j e
    exact Fin.ext (h.2 _ i.isLt _ j.isLt (congrArg Fin.val e))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨k,hk⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

/-- Coordinates in the two retained slots go to the even and odd
children. Padding and all other coordinates fill the remaining cells. -/
def refineOrder (m b : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < m then 2*f i else if i < b then i+m else
    if i < b+m then 2*f (i-b)+1 else i

theorem Order.refine (h : Order m f) (hm : m ≤ b) (hl : b+m ≤ l) :
    Order l (refineOrder m b f) := by
  constructor
  · intro i hi
    unfold refineOrder
    split_ifs
    · have := h.1 i (by omega);omega
    · omega
    · have := h.1 (i-b) (by omega);omega
    · omega
  intro i hi j hj e
  have a : i < m → f i < m := h.1 i
  have a' : i-b < m → f (i-b) < m := h.1 _
  have c : j < m → f j < m := h.1 j
  have c' : j-b < m → f (j-b) < m := h.1 _
  unfold refineOrder at e
  split_ifs at e <;> try omega
  · exact h.2 i (by omega) j (by omega) (by omega)
  · have := h.2 (i-b) (by omega) (j-b) (by omega) (by omega)
    omega

theorem even_slot (b : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    refineOrder m b f i = 2*f i := by simp [refineOrder,hi]

theorem odd_slot (f : ℕ → ℕ) (hm : m ≤ b) {i : ℕ} (hi : i < m) :
    refineOrder m b f (b+i) = 2*f i+1 := by
  rw [refineOrder,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  simp

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

def widthAt (n : ℕ) := (p n).link.c.m
def offset (n : ℕ) := (p n).link.H * (p n).link.d

def label : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id fun n prev =>
    refineOrder (widthAt r p n) (offset r p n) prev

theorem label_succ (n : ℕ) :
    label r p (n+1) = refineOrder (widthAt r p n) (offset r p n) (label r p n) := rfl

theorem offset_le (n : ℕ) : widthAt r p n ≤ offset r p n ∧
    offset r p n + widthAt r p n ≤ widthAt r p (n+1) := by
  have hd := (p n).link.step.data.larger.le
  have ht : (r.a (n+1)).state.threshold ≤ (p (n+1)).link.c.m := (p (n+1)).link.large
  rw [(p n).threshold,Nat.succ_mul] at ht
  exact ⟨hd.trans (Nat.le_mul_of_pos_left _ (p n).height),
    (Nat.add_le_add_left hd _).trans ht⟩

theorem order (n : ℕ) : Order (widthAt r p n) (label r p n) := by
  induction n with
  | zero => exact ⟨fun _ hi => hi,fun _ _ _ _ h => h⟩
  | succ n h => exact h.refine (offset_le r p n).1 (offset_le r p n).2

end Cells
end Budget

end Block
end Krylov
end TQ.Bands
end
