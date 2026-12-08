import KomorebiLp.DyadicWiring
import KomorebiLp.FiniteSplit

/-! Iterate the finite successors in the refined dyadic coordinate order. -/

namespace KomorebiLp.TowerBlock

open Module SlotOperators DyadicLayout DyadicWiring
open scoped ENNReal Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

structure Block (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  d : ℕ
  d_pos : 0 < d
  op : Coordinates 𝕜 p d →L[𝕜] Coordinates 𝕜 p d
  seed : Coordinates 𝕜 p d
  basis : Basis (Fin d) 𝕜 (Coordinates 𝕜 p d)
  cyclic : ∀ i, basis i = (op ^ i.val) seed
  nilpotent : op ^ d = 0

theorem Block.eq_of_cyclic_data (a b : Block 𝕜 p) (hd : a.d = b.d)
    (hop : HEq a.op b.op) (hseed : HEq a.seed b.seed) : a = b := by
  rcases a with ⟨da, ha, A, x, c, hc, hn⟩
  rcases b with ⟨db, hb, B, y, e, he, hm⟩
  change da = db at hd
  subst db
  have hA : A = B := eq_of_heq hop
  have hx : x = y := eq_of_heq hseed
  subst B
  subst y
  have hce : c = e := by ext i; rw [hc, he]
  subst e
  rfl

noncomputable def initial : Block 𝕜 p where
  d := 1
  d_pos := one_pos
  op := 0
  seed := PiLp.single p 0 1
  basis := PiLp.basisFun p 𝕜 (Fin 1)
  cyclic := fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi, PiLp.basisFun_apply, one_apply_eq_self]
  nilpotent := by simp

noncomputable def Block.budget (b : Block 𝕜 p) : ℝ :=
  Classical.choose (CoefficientBudget.exists_coefficient_budget b.op)

theorem Block.budget_ge_one (b : Block 𝕜 p) : 1 ≤ b.budget :=
  (Classical.choose_spec (CoefficientBudget.exists_coefficient_budget b.op)).1

theorem Block.budget_spec (b : Block 𝕜 p)
    (A : Coordinates 𝕜 p b.d →L[𝕜] Coordinates 𝕜 p b.d)
    (hA : A ∈ LinearMap.range (CoefficientBudget.squareEval b.op)) (hn : ‖A‖ ≤ 1) :
    ∃ q : 𝕜[X], Polynomial.aeval b.op (Polynomial.X ^ 2 * q) = A ∧ Split.weightedCost q ≤ b.budget :=
  (Classical.choose_spec (CoefficientBudget.exists_coefficient_budget b.op)).2 A hA hn

structure Step (b : Block 𝕜 p) (τ : ℝ) where
  m : MultiplierBlock.Multiplier (p := p) b.op b.d τ
  op : Slots p (Fin (m.N + 1)) (Coordinates 𝕜 p b.d) →L[𝕜] Slots p (Fin (m.N + 1)) (Coordinates 𝕜 p b.d)
  ε : 𝕜
  epsilon_ne : ε ≠ 0
  contractive : ‖op‖ ≤ 1
  near : ‖op - replicate b.op‖ ≤ τ
  seam : op ^ b.d = ε • m.Y
  nilpotent : op ^ (b.d * (m.N + 1)) = 0
  basis : Basis (Fin (b.d * (m.N + 1))) 𝕜 (Slots p (Fin (m.N + 1)) (Coordinates 𝕜 p b.d))
  cyclic : ∀ i, basis i = (op ^ i.val) (PiLp.single p 0 b.seed)

theorem exists_step (hp : p ≠ ⊤) (b : Block 𝕜 p) {τ : ℝ}
    (hτ : 0 < τ) (hn : ‖b.op‖ + τ ≤ 1) : Nonempty (Step b τ) := by
  obtain ⟨m, S, ε, hS, hnear, hε, hseam, hnil, ⟨c, hc⟩, _⟩ :=
    FiniteCoupling.exists_coupled_successor hp b.op b.seed b.basis b.cyclic b.d_pos b.nilpotent hτ hn
  exact ⟨⟨m, S, ε, hε, hS, hnear, hseam, hnil, c, hc⟩⟩

namespace Step

variable {b : Block 𝕜 p} {τ : ℝ} (s : Step b τ)

theorem n_pos : 0 < s.m.N := by have hd := b.d_pos; have h := s.m.enough; omega

theorem three_slots : 3 ≤ s.m.N + 1 := by have hd := b.d_pos; have h := s.m.enough; omega

noncomputable def next : Block 𝕜 p where
  d := b.d * (s.m.N + 1)
  d_pos := Nat.mul_pos b.d_pos (Nat.succ_pos _)
  op := conjugate (flatten s.n_pos) s.op
  seed := flatten s.n_pos (PiLp.single p 0 b.seed)
  basis := s.basis.map (flatten s.n_pos).toLinearEquiv
  cyclic := fun i => by
    change flatten s.n_pos (s.basis i) =
      ((conjugate (flatten s.n_pos) s.op) ^ i.val) (flatten s.n_pos (PiLp.single p 0 b.seed))
    rw [s.cyclic, ← map_pow, conjugate_apply, LinearIsometryEquiv.symm_apply_apply]
  nilpotent := by rw [← map_pow, s.nilpotent, map_zero]

theorem grow : 3 * b.d ≤ s.next.d := by
  change 3 * b.d ≤ b.d * (s.m.N + 1)
  rw [Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ s.three_slots

theorem norm_next_eq : ‖s.next.op‖ = ‖s.op‖ := norm_conjugate _ _

theorem norm_next_le (hp : p ≠ ⊤) : ‖s.next.op‖ ≤ ‖b.op‖ + τ := by
  rw [s.norm_next_eq]
  let R : Slots p (Fin (s.m.N + 1)) (Coordinates 𝕜 p b.d) →L[𝕜]
      Slots p (Fin (s.m.N + 1)) (Coordinates 𝕜 p b.d) := replicate b.op
  have hn := norm_add_le (s.op - R) R
  rw [sub_add_cancel] at hn
  have hr : ‖R‖ ≤ ‖b.op‖ := norm_replicate_le hp b.op
  have hnear : ‖s.op - R‖ ≤ τ := s.near
  linarith

theorem margin (B η : ℝ) (hη : 0 < η) :
    ∃ μ > (0 : ℝ), ∀ (v : Slots p (Fin (s.m.N + 1)) (Coordinates 𝕜 p b.d))
      (φ : Slots p (Fin (s.m.N + 1)) (Coordinates 𝕜 p b.d) →L[𝕜] 𝕜),
      ‖v‖ ≤ B → ‖φ‖ ≤ B → η ≤ ‖v 0‖ → η ≤ ‖φ.comp (FiniteCoupling.insert (Fin.last s.m.N))‖ →
      ∃ q : 𝕜[X], ‖Polynomial.aeval s.op (Polynomial.X ^ 2 * q)‖ ≤ 1 ∧
        μ ≤ RCLike.re (φ (Polynomial.aeval s.op (Polynomial.X ^ 2 * q) v)) :=
  FiniteCoupling.reach_multiplier b.op b.nilpotent b.d_pos s.m s.op s.ε s.seam s.nilpotent
    b.seed s.basis s.cyclic B η hη

end Step

end KomorebiLp.TowerBlock
