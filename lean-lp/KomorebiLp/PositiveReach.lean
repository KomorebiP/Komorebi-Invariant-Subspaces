import KomorebiLp.PositiveMatrixTower

/-! The finite reach witnesses measured in the same cell coordinates as the integral pairing. -/

namespace KomorebiLp.PositiveReach

open PositiveCompanion PositiveMatrixTower WeightedSuccessor
open scoped BigOperators

noncomputable def mass {d : ℕ} (w : Fin d → ℝ) (x : K d) : ℝ :=
  ∑ i, w i * ‖x i‖

noncomputable def endpointMass (n : ℕ) (b : Bool) (x : K (dim (n + 1))) : ℝ :=
  ∑ i, weights (n + 1) (slotIndex (dim n) (.inl (i, b))) *
    ‖x (slotIndex (dim n) (.inl (i, b)))‖

noncomputable def pair {d : ℕ} (w : Fin d → ℝ) (x y : K d) : ℂ :=
  ∑ i, (w i : ℂ) * x i * y i

private noncomputable def dualVector {d : ℕ} (w : Fin d → ℝ) (y : K d) : K d :=
  WithLp.toLp 2 (fun i => star ((w i : ℂ) * y i))

private theorem continuous_mass {d : ℕ} (w : Fin d → ℝ) : Continuous (mass w) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (EuclideanSpace.proj i).continuous.norm

private theorem continuous_endpointMass (n : ℕ) (b : Bool) : Continuous (endpointMass n b) := by
  unfold endpointMass
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (EuclideanSpace.proj (slotIndex (dim n) (.inl (i, b)))).continuous.norm

private theorem continuous_dualVector {d : ℕ} (w : Fin d → ℝ) : Continuous (dualVector w) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp
  exact continuous_pi fun i => continuous_star.comp
    (continuous_const.mul (EuclideanSpace.proj i).continuous)

private theorem compact_mass_ball {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) (r : ℝ) :
    IsCompact {x : K d | mass w x ≤ r} := by
  let box := Set.pi Set.univ (fun i : Fin d => Metric.closedBall (0 : ℂ) (r / w i))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have him : IsCompact (WithLp.toLp 2 '' box) :=
    hbox.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ))
  refine him.of_isClosed_subset (isClosed_le (continuous_mass w) continuous_const) ?_
  intro x hx
  refine ⟨WithLp.ofLp x, ?_, rfl⟩
  intro i _
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (le_div_iff₀ (hw i)).2
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => w j * ‖x j‖)
    (fun j _ => mul_nonneg (hw j).le (norm_nonneg _)) (Finset.mem_univ i)).trans hx

private theorem copy_apply (n : ℕ) (b : Bool) (x : K (dim (n + 1))) (i : Fin (dim n)) :
    ((standardCopies (dim n)).J b).adjoint x i = x (slotIndex (dim n) (.inl (i, b))) := by
  cases b
  · rw [slot_minus]
    exact coordMap_pull _ x i
  · rw [slot_plus]
    exact coordMap_pull _ x i

private theorem copy_nonzero_of_mass (n : ℕ) (b : Bool) (x : K (dim (n + 1)))
    (hx : 0 < endpointMass n b x) : ((standardCopies (dim n)).J b).adjoint x ≠ 0 := by
  intro he
  have hh (i : Fin (dim n)) : x (slotIndex (dim n) (.inl (i, b))) = 0 := by
    rw [← copy_apply n b x i, he]
    rfl
  simp [endpointMass, hh] at hx

private theorem copy_dual_nonzero_of_mass (n : ℕ) (b : Bool) (y : K (dim (n + 1)))
    (hy : 0 < endpointMass n b y) :
    ((standardCopies (dim n)).J b).adjoint (dualVector (weights (n + 1)) y) ≠ 0 := by
  intro he
  have hh (i : Fin (dim n)) : y (slotIndex (dim n) (.inl (i, b))) = 0 := by
    let j : Fin (dim (n + 1)) := slotIndex (dim n) (.inl (i, b))
    have hj : dualVector (weights (n + 1)) y j = 0 := by
      exact (copy_apply n b (dualVector (weights (n + 1)) y) i).symm.trans
        (congrArg (fun z : K (dim n) => z i) he)
    change star ((weights (n + 1) j : ℂ) * y j) = 0 at hj
    have hj' := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hj
    exact (mul_eq_zero.mp hj').resolve_left
      (Complex.ofReal_ne_zero.mpr (cell_length_pos (n + 1) j).ne')
  simp [endpointMass, hh] at hy

private theorem inner_dualVector {d : ℕ} (w : Fin d → ℝ) (x y : K d) :
    inner ℂ (dualVector w y) x = pair w x y := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change x i * star (star ((w i : ℂ) * y i)) = _
  rw [star_star]
  ring

/-- A common lower bound for the weighted pairing on all of the good leaf tests. -/
theorem exists_margin (n : ℕ) (s : Stage (n + 1)) :
    ∃ m > 0, ∀ x y : K (dim (n + 1)),
      mass (weights (n + 1)) x ≤ 2 → mass (weights (n + 1)) y ≤ 2 →
      1 / 4 ≤ endpointMass n false x → 1 / 4 ≤ endpointMass n true y →
      ∃ A ∈ squareIdeal s.op, Bound (weights (n + 1)) A 1 ∧
        m ≤ (pair (weights (n + 1)) (A x) y).re := by
  let w := weights (n + 1)
  let tests : Set (K (dim (n + 1)) × K (dim (n + 1))) :=
    ({x | mass w x ≤ 2} ×ˢ {y | mass w y ≤ 2}) ∩
      {z | 1 / 4 ≤ endpointMass n false z.1 ∧ 1 / 4 ≤ endpointMass n true z.2}
  have hball := compact_mass_ball w (cell_length_pos (n + 1)) 2
  have hc : IsCompact tests := (hball.prod hball).inter_right
    ((isClosed_le continuous_const ((continuous_endpointMass n false).comp continuous_fst)).inter
      (isClosed_le continuous_const ((continuous_endpointMass n true).comp continuous_snd)))
  let F : K (dim (n + 1)) × K (dim (n + 1)) → _ := fun z => (z.1, dualVector w z.2)
  have hF : Continuous F := continuous_fst.prodMk ((continuous_dualVector w).comp continuous_snd)
  obtain ⟨m, hm, hreach⟩ := weighted_reach_on_compact s.triangular w
    (cell_length_pos (n + 1)) (F '' tests) (hc.image hF) (by
      rintro _ ⟨⟨x, y⟩, ⟨_, hx, hy⟩, rfl⟩
      exact ⟨copy_nonzero_of_mass n false x (by linarith),
        copy_dual_nonzero_of_mass n true y (by linarith)⟩)
  refine ⟨m, hm, fun x y hx hy hmx hmy => ?_⟩
  obtain ⟨A, hA, hbound, hmix⟩ := hreach (F (x, y)) ⟨(x, y), ⟨⟨hx, hy⟩, hmx, hmy⟩, rfl⟩
  change m ≤ (inner ℂ (A x) (dualVector w y)).re at hmix
  rw [← inner_conj_symm, Complex.conj_re] at hmix
  exact ⟨A, hA, hbound, hmix.trans_eq (congrArg Complex.re (inner_dualVector w (A x) y))⟩

end KomorebiLp.PositiveReach
