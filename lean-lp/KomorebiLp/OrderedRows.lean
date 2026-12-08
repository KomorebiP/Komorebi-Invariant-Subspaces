import KomorebiLp.OrderedBlocks

/-! Row geometry of the ordered companion matrices. -/

namespace KomorebiLp.OrderedBlocks

open Matrix

variable {R : Type*} [CommRing R]

@[simp] theorem stack_left_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) (i j : Fin m) :
    stack A B τ (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = A i j := by
  simp [stack]

@[simp] theorem stack_left_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) (i : Fin m) (j : Fin n) :
    stack A B τ (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = 0 := by
  simp [stack]

@[simp] theorem stack_right_left {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) (i : Fin n) (j : Fin m) :
    stack A B τ (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = bridge τ m n i j := by
  simp [stack]

@[simp] theorem stack_right_right {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (τ : R) (i j : Fin n) :
    stack A B τ (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) = B i j := by
  simp [stack]

/-- The lower entries are determined by the distance to the diagonal. -/
theorem matrix_lower (r : ℝ →+* R) (x : R) (τ : ℝ) (bs : List Block)
    (i j : Fin (size bs)) (hij : j.val < i.val) :
    matrix r x τ bs i j = if j.val + 1 = i.val then r τ else 0 := by
  induction bs with
  | nil => exact i.elim0
  | cons b bs ih =>
    change Fin (b.size + size bs) at i j
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [matrix, stack_left_left]
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hij ⊢
      cases b with
      | real a => have hi : i.val < 1 := i.isLt; omega
      | pair a b =>
        fin_cases i <;> fin_cases j <;> simp_all [Block.matrix, RealBlocks.companion]
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · simp only [matrix, stack_right_left, bridge]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      have hj := j.isLt
      simp only [show (i.val = 0 ∧ j.val + 1 = b.size) ↔ j.val + 1 = b.size + i.val by omega]
      split_ifs with h <;> simp [h]
    · simp only [matrix, stack_right_right]
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hij ⊢
      rw [ih i j (by omega)]
      simp only [show (b.size + j.val + 1 = b.size + i.val) ↔ j.val + 1 = i.val by omega]

/-- There are no entries above the first superdiagonal. -/
theorem matrix_far_upper (r : ℝ →+* R) (x : R) (τ : ℝ) (bs : List Block)
    (i j : Fin (size bs)) (hij : i.val + 1 < j.val) : matrix r x τ bs i j = 0 := by
  induction bs with
  | nil => exact i.elim0
  | cons b bs ih =>
    change Fin (b.size + size bs) at i j
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hij
      cases b with
      | real a => have hj : j.val < 1 := j.isLt; omega
      | pair a b => have hj : j.val < 2 := j.isLt; omega
    · simp only [matrix, stack_left_right]
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · simp only [matrix, stack_right_right]
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hij
      exact ih i j (by omega)

theorem first_row (r : ℝ →+* R) (x : R) (τ : ℝ) (a : ℝ) (bs : List Block)
    (j : Fin (size (.real a :: bs))) :
    matrix r x τ (.real a :: bs) 0 j = if j.val = 0 then r a * x else 0 := by
  have hzero : (0 : Fin (size (.real a :: bs))) = finSumFinEquiv (.inl (0 : Fin 1)) := by
    apply Fin.ext
    rfl
  rw [hzero]
  rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
  · have hj : j = 0 := Subsingleton.elim _ _
    simp only [matrix, stack_left_left]
    simp [hj, Block.matrix]
  · simp only [matrix, stack_left_right]
    simp [finSumFinEquiv_apply_right]

theorem last_column (r : ℝ →+* R) (x : R) (τ : ℝ) (a : ℝ) (bs : List Block)
    (i j : Fin (size (bs ++ [.real a]))) (hj : j.val + 1 = size (bs ++ [.real a])) :
    matrix r x τ (bs ++ [.real a]) i j = if i = j then r a * x else 0 := by
  induction bs with
  | nil =>
    change Fin 1 at i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj' : j = 0 := Subsingleton.elim _ _
    rw [hi, hj', ite_eq_left rfl]
    simpa using (first_row r x τ a [] (0 : Fin 1))
  | cons b bs ih =>
    change Fin (b.size + size (bs ++ [.real a])) at i j
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [List.cons_append, size, finSumFinEquiv_apply_left, Fin.val_castAdd] at hj
      have hs : size (bs ++ [.real a]) = size bs + 1 := by simp [size_append, size, Block.size]
      have hlt := j.isLt
      omega
    · simp only [List.cons_append, size, finSumFinEquiv_apply_right, Fin.val_natAdd] at hj
      rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩
      · simp only [List.cons_append, matrix, stack_left_right, Equiv.apply_eq_iff_eq, Sum.inl_ne_inr, ite_false]
      · simp only [List.cons_append, matrix, stack_right_right, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
        exact ih i j (by omega)

/-- A diagonal entry is the real part of a multiplier in the block containing its row. -/
theorem diagonal_of_prefix (r : ℝ →+* R) (x : R) (τ : ℝ) (pre post : List Block)
    (i : Fin (size (pre ++ post))) (hi : i.val < size pre) :
    ∃ w ∈ roots pre, matrix r x τ (pre ++ post) i i = r w.re * x := by
  induction pre with
  | nil => simp [size] at hi
  | cons b pre ih =>
    change Fin (b.size + size (pre ++ post)) at i
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩
    · simp only [List.cons_append, matrix, stack_left_left]
      cases b with
      | real a =>
        refine ⟨(a : ℂ), ?_, ?_⟩
        · exact Multiset.mem_add.mpr (Or.inl (by simp [Block.roots]))
        · simp [Block.matrix]
      | pair a b =>
        refine ⟨z a b, ?_, ?_⟩
        · exact Multiset.mem_add.mpr (Or.inl (by simp [Block.roots]))
        · fin_cases i <;> simp [Block.matrix, RealBlocks.companion, z, Complex.mul_re]
    · simp only [size, finSumFinEquiv_apply_right, Fin.val_natAdd] at hi
      obtain ⟨w, hw, he⟩ := ih i (by omega)
      exact ⟨w, Multiset.mem_add.mpr (Or.inr hw), by simpa only [List.cons_append, matrix, stack_right_right]⟩

theorem superdiagonal_entry (r : ℝ →+* R) (x : R) (τ : ℝ) (bs : List Block)
    (i j : Fin (size bs)) (hij : i.val + 1 = j.val) :
    matrix r x τ bs i j = 0 ∨
      ∃ w ∈ roots bs, matrix r x τ bs i j = -(r w.im ^ 2 * x ^ 2 * r τ⁻¹) := by
  induction bs with
  | nil => exact i.elim0
  | cons b bs ih =>
    change Fin (b.size + size bs) at i j
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hij
      cases b with
      | real a => have hj : j.val < 1 := j.isLt; omega
      | pair a b =>
        right
        refine ⟨z a b, Multiset.mem_add.mpr (Or.inl (by simp [Block.roots])), ?_⟩
        simp only [matrix, stack_left_left]
        fin_cases i <;> fin_cases j <;> simp_all [Block.matrix, RealBlocks.companion, z, Complex.mul_im]
    · exact Or.inl (by simp only [matrix, stack_left_right])
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hij
      rcases ih i j (by omega) with hzero | ⟨w, hw, he⟩
      · exact Or.inl (by simpa only [matrix, stack_right_right] using hzero)
      · exact Or.inr ⟨w, Multiset.mem_add.mpr (Or.inr hw), by simpa only [matrix, stack_right_right]⟩

theorem interior_diagonal (r : ℝ →+* R) (x : R) (τ : ℝ) (middle : List Block)
    (i : Fin (size (withEndpoints middle))) (hfirst : 0 < i.val) (hlast : i.val + 1 < size (withEndpoints middle)) :
    ∃ w ∈ roots middle, matrix r x τ (withEndpoints middle) i i = r w.re * x := by
  change Fin (1 + size (middle ++ [.real 1])) at i
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩
  · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hfirst
    have hi := i.isLt
    omega
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, withEndpoints, size,
      Block.size] at hlast
    have hs : size (middle ++ [.real 1]) = size middle + 1 := by simp [size_append, size, Block.size]
    obtain ⟨w, hw, he⟩ := diagonal_of_prefix r x τ middle [.real 1] i (by omega)
    exact ⟨w, hw, by simpa only [withEndpoints, matrix, stack_right_right] using he⟩

end KomorebiLp.OrderedBlocks
