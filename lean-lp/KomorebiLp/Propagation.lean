import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! Iterating the two-endpoint splitting construction on a finite binary tree. -/

namespace KomorebiLp.Propagation

variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)]

/-- A complete binary tree of depth k labelled by elements of stage n at its leaves. -/
def Leaves (V : ℕ → Type*) (n : ℕ) : ℕ → Type _
  | 0 => V n
  | k + 1 => Leaves V n k × Leaves V n k

def admissible (P : ∀ n, V n → Prop) (n : ℕ) :
    ∀ k, Leaves V n k → Prop
  | 0, a => P n a
  | k + 1, a => admissible P n k a.1 ∧ admissible P n k a.2

def assemble (split : ∀ i, V i → V i → V (i + 1)) (n : ℕ) :
    ∀ k, Leaves V n k → V (n + k)
  | 0, a => a
  | k + 1, a => split (n + k) (assemble split n k a.1) (assemble split n k a.2)

def errorSum (γ : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => errorSum γ n k + γ (n + k)

theorem split_tree (P : ∀ n, V n → Prop) (split : ∀ i, V i → V i → V (i + 1))
    (γ : ℕ → ℝ)
    (hlip : ∀ i (a b a' b' : V i), ‖split i a b - split i a' b'‖ ≤ max ‖a - a'‖ ‖b - b'‖)
    (hstep : ∀ i (a b : V i), P i a → P i b →
      ∃ c : V (i + 1), P (i + 1) c ∧ ‖c - split i a b‖ ≤ γ i)
    (n : ℕ) : ∀ k (a : Leaves V n k), admissible P n k a →
      ∃ c : V (n + k), P (n + k) c ∧ ‖c - assemble split n k a‖ ≤ errorSum γ n k := by
  intro k
  induction k with
  | zero =>
    intro a ha
    change V n at a
    exact ⟨a, ha, by change ‖a - a‖ ≤ 0; simp⟩
  | succ k ih =>
    intro a ha
    change admissible P n k a.1 ∧ admissible P n k a.2 at ha
    obtain ⟨u, hu, heu⟩ := ih a.1 ha.1
    obtain ⟨v, hv, hev⟩ := ih a.2 ha.2
    obtain ⟨c, hc, hec⟩ := hstep (n + k) u v hu hv
    refine ⟨c, hc, ?_⟩
    let target := split (n + k) (assemble split n k a.1) (assemble split n k a.2)
    change ‖c - target‖ ≤ errorSum γ n k + γ (n + k)
    have hgap : ‖split (n + k) u v - target‖ ≤ errorSum γ n k :=
      (hlip (n + k) u v _ _).trans (max_le heu hev)
    calc
      _ = ‖(c - split (n + k) u v) + (split (n + k) u v - target)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖c - split (n + k) u v‖ + ‖split (n + k) u v - target‖ := norm_add_le _ _
      _ ≤ _ := by linarith

end KomorebiLp.Propagation
