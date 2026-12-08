import KomorebiLp.CommonCyclic
import KomorebiLp.CommonMultiplier
import KomorebiLp.TowerBlock

/-! Sew one real successor with a uniform error bound across exponents and fields. -/

namespace KomorebiLp.CommonSuccessor

open CommonMatrix CommonCyclic CommonSlots CommonMultiplier DyadicLayout DyadicWiring OrderedBlocks
open scoped ENNReal Polynomial
open Polynomial

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure Block (d : ℕ) where
  op : Matrix (Fin d) (Fin d) ℝ
  seed : Fin d → ℝ
  nilpotent : op ^ d = 0
  cyclic : IsUnit (columns op seed)

def UniformBound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ → ‖realAction (𝕜 := 𝕜) (p := p) A‖ ≤ r

structure Order (d : ℕ) (τ : ℝ) where
  mid : List OrderedBlocks.Block
  enough : 2 * d ≤ size mid
  small : ∀ b ∈ mid, ∀ w ∈ b.roots, ‖w‖ ≤ τ
  cancels : (X : ℂ[X]) ^ d ∣ reciprocalProduct (roots (withEndpoints mid)) - 1

namespace Order

def count {d : ℕ} {τ : ℝ} (o : Order d τ) : ℕ := size (withEndpoints o.mid) - 1

theorem count_succ {d : ℕ} {τ : ℝ} (o : Order d τ) :
    o.count + 1 = size (withEndpoints o.mid) := by
  unfold count
  have h := withEndpoints_size o.mid
  omega

theorem count_pos {d : ℕ} {τ : ℝ} (o : Order d τ) : 0 < o.count := by
  have h := withEndpoints_size o.mid
  have he := o.count_succ
  omega

end Order

noncomputable def repeated {d : ℕ} {τ : ℝ} (b : Block d) (o : Order d τ) :
    Matrix (Fin (d * (o.count + 1))) (Fin (d * (o.count + 1))) ℝ :=
  pack o.count_pos (Matrix.diagonal (fun _ : Fin (o.count + 1) => b.op))

noncomputable def multiplier {d : ℕ} {τ : ℝ} (b : Block d) (o : Order d τ) :
    Matrix (Fin (d * (o.count + 1))) (Fin (d * (o.count + 1))) ℝ :=
  pack o.count_pos (CommonMultiplier.matrix b.op b.nilpotent τ o.mid o.count_succ)

structure Step {d : ℕ} (b : Block d) (τ : ℝ) where
  order : Order d τ
  next : Block (d * (order.count + 1))
  ε : ℝ
  epsilon_ne : ε ≠ 0
  seam : next.op ^ d = ε • multiplier b order
  near : UniformBound (next.op - repeated b order) τ
  seed_eq : ∀ i j, next.seed (layout order.count_pos (i, j)) = if i = 0 then b.seed j else 0

theorem exists_step {d : ℕ} (b : Block d) (hd : 0 < d) (hnorm : UniformBound b.op 1)
    {τ : ℝ} (hτ : 0 < τ) : Nonempty (Step b τ) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨mid, hsize, hsmall, hprod⟩ := exists_ordered_multipliers d hd τ hτ
  let o : Order d τ := ⟨mid, hsize, hsmall, hprod⟩
  let N := o.count
  let D := d * (N + 1)
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.mul_pos hd (Nat.succ_pos N)
  let δ := τ / (D : ℝ) ^ 2
  have hδ : 0 < δ := div_pos hτ (pow_pos hD _)
  let t := realAction (𝕜 := ℝ) (p := 1) b.op
  have ht : t ^ d = 0 := by dsimp [t]; rw [← map_pow, b.nilpotent, map_zero]
  have hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  let m := MultiplierBlock.from_ordered hp t ht hd (hnorm ℝ 1 hp) hτ mid hsize hsmall hprod
  let F := flatten (𝕜 := ℝ) (p := 1) (d := d) (N := m.N) (show 0 < m.N from o.count_pos)
  let w := seed (𝕜 := ℝ) 1 b.seed
  obtain ⟨S, ε, hε, hδS, hSY, hS0, C, hC⟩ :=
    FiniteCoupling.sew_multiplier_of_bound t w (basis b.op b.seed b.cyclic)
      (basis_cyclic b.op b.seed b.cyclic) hd ht hτ hδ m
  let U : Matrix (Fin D) (Fin D) ℝ := (action (𝕜 := ℝ) (p := 1) (ι := Fin D)).symm (conjugate F S)
  have hU : realAction (p := 1) U = conjugate F S := by
    rw [realAction_eq_action, RingEquiv.apply_symm_apply]
  let w' (i : Fin D) := F (PiLp.single 1 0 w) i
  have hseed : seed (𝕜 := ℝ) 1 w' = F (PiLp.single 1 0 w) := by ext i; exact Algebra.algebraMap_self_apply _
  have hnil : U ^ D = 0 := by
    apply (action (𝕜 := ℝ) (p := 1)).injective
    rw [← realAction_eq_action, ← realAction_eq_action, map_pow, map_zero, hU]
    exact (map_pow (conjugate F) S (d * (m.N + 1))).symm.trans (by rw [hS0, map_zero])
  have hcyc : IsUnit (columns U w') := by
    apply columns_isUnit (p := 1) U w' (C.map F.toLinearEquiv)
    intro i
    change F (C i) = _
    have hi := hC i
    rw [hi, hU, hseed, ← map_pow (conjugate F) S]
    change F ((S ^ i.val) (PiLp.single 1 0 w)) = F ((S ^ i.val) (F.symm (F (PiLp.single 1 0 w))))
    rw [F.symm_apply_apply]
  have hY : conjugate F m.Y = realAction (p := 1) (multiplier b o) :=
    ordered_action hp b.op b.nilpotent hd (hnorm ℝ 1 hp) hτ mid hsize hsmall hprod o.count_succ o.count_pos
  have hseam : U ^ d = ε • multiplier b o := by
    apply (action (𝕜 := ℝ) (p := 1)).injective
    rw [← realAction_eq_action, ← realAction_eq_action, map_pow, hU, ← map_pow (conjugate F) S, hSY,
      map_smul, realAction_smul]
    exact congrArg (fun A : Space ℝ 1 (Fin D) →L[ℝ] Space ℝ 1 (Fin D) => ε • A) hY
  have hX : conjugate F (SlotOperators.replicate t) = realAction (p := 1) (repeated b o) :=
    replicate_matrix o.count_pos b.op
  have hδU : ‖realAction (𝕜 := ℝ) (p := 1) (U - repeated b o)‖ ≤ δ := by
    rw [map_sub, hU, ← hX]
    change ‖conjugate F S - conjugate F (SlotOperators.replicate t)‖ ≤ δ
    rw [← map_sub (conjugate F) S (SlotOperators.replicate t), norm_conjugate]
    exact hδS
  refine ⟨⟨o, ⟨U, w', hnil, hcyc⟩, ε, hε, hseam, ?_, ?_⟩⟩
  · intro 𝕜 inst p instp _
    apply (norm_realAction_compare (𝕜 := 𝕜) (p := p) (q := 1) (U - repeated b o)).trans
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hδU (by positivity)).trans_eq
      (by change (D : ℝ) ^ 2 * (τ / (D : ℝ) ^ 2) = τ; field_simp)
  · intro i j
    change flatten (𝕜 := ℝ) (p := 1) (d := d) o.count_pos (PiLp.single 1 0 w)
      (layout o.count_pos (i, j)) = _
    rw [flatten_entry]
    by_cases h : i = 0
    · subst i
      rw [ite_eq_left rfl, PiLp.single_eq_same]
      exact Algebra.algebraMap_self_apply _
    · rw [ite_eq_right h, PiLp.single_eq_of_ne 1 h]
      rfl

section Realization

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def realize {d : ℕ} (b : Block d) (hd : 0 < d) : TowerBlock.Block 𝕜 p where
  d := d
  d_pos := hd
  op := realAction b.op
  seed := seed p b.seed
  basis := basis b.op b.seed b.cyclic
  cyclic := basis_cyclic b.op b.seed b.cyclic
  nilpotent := by rw [← map_pow, b.nilpotent, map_zero]

namespace Step

variable {d : ℕ} {τ : ℝ} {b : Block d} (s : Step b τ)

noncomputable def realizeMultiplier (hp : p ≠ ⊤) (hd : 0 < d) (hτ : 0 < τ) (hn : UniformBound b.op 1) :
    MultiplierBlock.Multiplier (p := p) (realAction (𝕜 := 𝕜) (p := p) b.op) d τ :=
  MultiplierBlock.from_ordered hp (realAction (𝕜 := 𝕜) (p := p) b.op)
    (nilpotent_realAction (𝕜 := 𝕜) (p := p) b.op b.nilpotent) hd
    (hn 𝕜 p hp) hτ s.order.mid s.order.enough s.order.small s.order.cancels

omit [Fact (1 ≤ p)] in
theorem seed_apply_layout (i : Fin (s.order.count + 1)) (j : Fin d) :
    seed (𝕜 := 𝕜) p s.next.seed (layout s.order.count_pos (i, j)) =
      (PiLp.single (β := fun _ : Fin (s.order.count + 1) => Coordinates 𝕜 p d) p 0
        (seed (𝕜 := 𝕜) p b.seed) i) j := by
  change (s.next.seed (layout s.order.count_pos (i, j)) : 𝕜) =
    (PiLp.single (β := fun _ : Fin (s.order.count + 1) => Coordinates 𝕜 p d) p 0
      (seed (𝕜 := 𝕜) p b.seed) i) j
  rw [s.seed_eq]
  by_cases h : i = 0
  · subst i
    rw [ite_eq_left rfl, PiLp.single_eq_same]
    rfl
  · rw [ite_eq_right h, PiLp.single_eq_of_ne p h]
    simp

theorem realizeSeed :
    flatten s.order.count_pos (PiLp.single p 0 (seed (𝕜 := 𝕜) p b.seed)) =
      seed (𝕜 := 𝕜) p s.next.seed := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (layout s.order.count_pos).surjective k
  rw [flatten_entry]
  exact (s.seed_apply_layout (p := p) (𝕜 := 𝕜) i j).symm

theorem realized_norm_next (hp : p ≠ ⊤) :
    ‖realAction (𝕜 := 𝕜) (p := p) s.next.op‖ ≤ ‖realAction (𝕜 := 𝕜) (p := p) b.op‖ + τ := by
  have hX : ‖realAction (𝕜 := 𝕜) (p := p) (repeated b s.order)‖ ≤ ‖realAction (𝕜 := 𝕜) (p := p) b.op‖ := by
    rw [repeated, ← replicate_matrix (𝕜 := 𝕜) (p := p), norm_conjugate]
    exact SlotOperators.norm_replicate_le hp _
  have hdif := s.near 𝕜 p hp
  rw [map_sub] at hdif
  have h := norm_add_le
    (realAction (𝕜 := 𝕜) (p := p) s.next.op - realAction (repeated b s.order))
    (realAction (repeated b s.order))
  rw [sub_add_cancel] at h
  linarith

noncomputable def realizeStep (hp : p ≠ ⊤) (hd : 0 < d) (hτ : 0 < τ)
    (hn : UniformBound b.op 1) (hnext : UniformBound s.next.op 1) :
    TowerBlock.Step (realize (𝕜 := 𝕜) (p := p) b hd) τ := by
  let m := s.realizeMultiplier (𝕜 := 𝕜) hp hd hτ hn
  let F := flatten (𝕜 := 𝕜) (p := p) (d := d) s.order.count_pos
  let U := realAction (𝕜 := 𝕜) (p := p) s.next.op
  let S := conjugate F.symm U
  have hS : conjugate F S = U := by ext x; simp [S]
  have hY : conjugate F m.Y = realAction (p := p) (multiplier b s.order) :=
    ordered_action hp b.op b.nilpotent hd (hn 𝕜 p hp) hτ s.order.mid s.order.enough s.order.small
      s.order.cancels s.order.count_succ s.order.count_pos
  let C := (basis (p := p) s.next.op s.next.seed s.next.cyclic).map F.symm.toLinearEquiv
  refine ⟨m, S, (s.ε : 𝕜), ?_, ?_, ?_, ?_, ?_, C, ?_⟩
  · exact_mod_cast s.epsilon_ne
  · exact (norm_conjugate _ _).trans_le (hnext 𝕜 p hp)
  · have h := s.near 𝕜 p hp
    rw [map_sub, repeated, ← replicate_matrix (𝕜 := 𝕜) (p := p)] at h
    change ‖U - conjugate F (SlotOperators.replicate (realAction b.op))‖ ≤ τ at h
    rw [← hS, ← map_sub, norm_conjugate] at h
    exact h
  · change S ^ d = (s.ε : 𝕜) • m.Y
    apply (conjugate F).injective
    rw [map_pow, hS, ← map_pow, s.seam,
      realAction_smul, map_smul, hY]
  · change (conjugate F.symm U) ^ (d * (s.order.count + 1)) = 0
    rw [← map_pow, ← map_pow realAction, s.next.nilpotent, map_zero, map_zero]
  · intro i
    change F.symm (basis (p := p) s.next.op s.next.seed s.next.cyclic i) =
      (S ^ i.val) (PiLp.single p 0 (seed p b.seed))
    rw [basis_cyclic, ← s.realizeSeed, ← map_pow (conjugate F.symm) U]
    rfl

theorem realizeStep_next (hp : p ≠ ⊤) (hd : 0 < d) (hτ : 0 < τ)
    (hn : UniformBound b.op 1) (hnext : UniformBound s.next.op 1) :
    (s.realizeStep (𝕜 := 𝕜) (p := p) hp hd hτ hn hnext).next =
      realize s.next (Nat.mul_pos hd (Nat.succ_pos _)) := by
  refine TowerBlock.Block.eq_of_cyclic_data
    (s.realizeStep (𝕜 := 𝕜) (p := p) hp hd hτ hn hnext).next
    (realize s.next (Nat.mul_pos hd (Nat.succ_pos _))) rfl ?_ ?_ <;> apply heq_of_eq
  · let F := flatten (𝕜 := 𝕜) (p := p) (d := d) s.order.count_pos
    change conjugate F (conjugate F.symm (realAction s.next.op)) = realAction s.next.op
    ext x
    simp
  · exact s.realizeSeed

end Step

end Realization

end KomorebiLp.CommonSuccessor
