/-
Derived from Pedro Tradacete's InvariantSubspacePositiveOperators at commit
b11b1dedded21cfb798c612180bd9423eb8c4a70, licensed under Apache-2.0.
Only the finite interval partition and its volume are ported.
-/
import KomorebiLp.PositiveCompanion.Step
import Mathlib.MeasureTheory.Constructions.UnitInterval

noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology ComplexOrder

namespace KomorebiLp.PositiveCompanion

abbrev lebesgue := (volume : Measure unitInterval)
/-- §3. The dimensions for the enlargement in the proof of Proposition 2.2. -/
def dim : ℕ → ℕ
  | 0 => 1
  | n + 1 => stepDim (dim n)

theorem dim_ge (n : ℕ) : n + 1 ≤ dim n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 1 ≤ dim n + 1 + dim n * blocks (dim n)
    omega

def dyadic (k : ℕ) : ℝ := (2⁻¹ : ℝ) ^ k

/-- §3. Interval endpoints, interpreted as a half-open interval of the unit interval. -/
structure Cell where
  left : ℝ
  right : ℝ

def Cell.carrier (c : Cell) : Set unitInterval := Subtype.val ⁻¹' Set.Ico c.left c.right
def Cell.length (c : Cell) := c.right - c.left
def Cell.half (c : Cell) (rightHalf : Bool) : Cell :=
  let mid := (c.left + c.right) / 2
  if rightHalf then ⟨mid, c.right⟩ else ⟨c.left, mid⟩

/-- §3. The complementary coordinates subdivide the next shell into equal intervals. -/
def freshCell (n r : ℕ) : Cell :=
  let count := dim (n + 1) - 2 * dim n
  let a := 1 - dyadic (n + 1)
  let width := (1 - dyadic (n + 2) - a) / count
  ⟨a + r * width, a + (r + 1 : ℝ) * width⟩

/-- §3. The old minus and plus copies get the two halves. The extra scalar is fresh slot zero.
Other fresh slots follow the lexicographic block ordering of Proposition 2.2. -/
def intervalAt : ℕ → ℕ → Cell
  | 0, _ => ⟨0, 1 / 2⟩
  | n + 1, i =>
    let d := dim n
    let m := blocks d
    let offset := i - (d + 1)
    if i < d then (intervalAt n i).half false
    else if i = d then freshCell n 0
    else if offset % m = 0 then (intervalAt n (offset / m)).half true
    else freshCell n (1 + (offset / m) * (m - 1) + (offset % m - 1))

/-- §3. The cell of a valid coordinate at level n. -/
def cell (n : ℕ) (i : Fin (dim n)) := intervalAt n i.val

private def freshCount (d : ℕ) := 1 + d * (blocks d - 1)

private theorem freshCount_eq (d : ℕ) : stepDim d - 2*d = freshCount d := by
  have hm : 1 ≤ blocks d := le_trans (by decide : 1 ≤ 2) (le_max_left ..)
  have he := Nat.mul_add d (blocks d - 1) 1
  rw [Nat.sub_add_cancel hm, Nat.mul_one] at he
  unfold stepDim freshCount
  omega

private def cut (n : ℕ) := 1 - dyadic (n+1)
private def width (n : ℕ) := (cut (n+1) - cut n) / (freshCount (dim n) : ℝ)

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := pow_pos (by norm_num) _
private theorem dyadic_succ (n : ℕ) : dyadic (n+1) = dyadic n / 2 := by simp [dyadic, pow_succ, div_eq_mul_inv]
private theorem width_spec (n : ℕ) : 0 < width n ∧ width n ≤ dyadic (n+1) ∧
    cut n + (freshCount (dim n) : ℝ) * width n = cut (n+1) := by
  have hc : (1:ℝ) ≤ freshCount (dim n) := by exact_mod_cast (show 1 ≤ freshCount (dim n) by unfold freshCount; omega)
  have hd := dyadic_pos (n+1)
  have hw : cut (n+1) - cut n = dyadic (n+1) / 2 := by unfold cut; rw [dyadic_succ (n+1)]; ring
  unfold width
  refine ⟨div_pos (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hc)]
  · field_simp [show (freshCount (dim n) : ℝ) ≠ 0 by linarith]; ring

private theorem fresh_eq (n r : ℕ) : freshCell n r =
    ⟨cut n + r * width n, cut n + (r+1 : ℝ) * width n⟩ := by
  simp only [freshCell, width, cut, dim, freshCount_eq]

theorem cell_length_le_dyadic (n : ℕ) (i : Fin (dim n)) : (cell n i).length ≤ dyadic n := by
  suffices ∀ j, (intervalAt n j).length ≤ dyadic n from this i
  clear i
  induction n with
  | zero => intro j; norm_num [intervalAt, Cell.length, dyadic]
  | succ n ih =>
    have half (k : ℕ) (b : Bool) : ((intervalAt n k).half b).length ≤ dyadic (n+1) := by
      have h := ih k
      rw [dyadic_succ]
      cases b <;> simp only [Cell.half, Bool.false_eq_true, ite_false, ite_true, Cell.length] at * <;> linarith
    have fresh (r : ℕ) : (freshCell n r).length ≤ dyadic (n+1) := by
      rw [fresh_eq]; change _ - _ ≤ _
      linarith only [(width_spec n).2.1]
    intro j
    simp only [intervalAt]
    split <;> first | apply half | split <;> first | apply fresh | split <;> first | apply half | apply fresh

abbrev FreshSlot (d : ℕ) := Fin 1 ⊕ Fin d × Fin (blocks d - 1)
abbrev Slot (d : ℕ) := (Fin d × Bool) ⊕ FreshSlot d

private def freshRank (d : ℕ) : FreshSlot d ≃ Fin (freshCount d) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def rearrange (d : ℕ) : Slot d ≃ (Fin d ⊕ Fin 1) ⊕ Fin d × (Fin 1 ⊕ Fin (blocks d - 1)) where
  toFun
    | .inl (i, false) => .inl (.inl i)
    | .inl (i, true) => .inr (i, .inl 0)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr (i,j)) => .inr (i, .inr j)
  invFun
    | .inl (.inl i) => .inl (i, false)
    | .inr (i, .inl _) => .inl (i, true)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (i, .inr j) => .inr (.inr (i,j))
  left_inv := by rintro (⟨i, _ | _⟩ | (j | ⟨i,j⟩)) <;> rfl
  right_inv := by
    rintro ((i | j) | ⟨i, j | j⟩) <;> try rfl
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

def slotIndex (d : ℕ) : Slot d ≃ Fin (stepDim d) :=
  let copy : Fin 1 ⊕ Fin (blocks d - 1) ≃ Fin (blocks d) :=
    finSumFinEquiv.trans (finCongr (by unfold blocks; omega))
  (rearrange d).trans ((Equiv.sumCongr finSumFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) copy).trans finProdFinEquiv)).trans finSumFinEquiv)

theorem slot_minus (d : ℕ) (i : Fin d) :
    slotIndex d (.inl (i,false)) = (standardCopies d).minus i := by rfl

theorem slot_plus (d : ℕ) (i : Fin d) :
    slotIndex d (.inl (i,true)) = (standardCopies d).plus i := by
  apply Fin.ext
  change d + 1 + (0 + blocks d * i.val) = d + 1 + i.val * blocks d + 0
  simp [Nat.mul_comm]

private theorem cell_slot (n : ℕ) (s : Slot (dim n)) :
    cell (n+1) (slotIndex (dim n) s) =
      s.elim (fun p => (cell n p.1).half p.2) (fun u => freshCell n (freshRank _ u).val) := by
  let d := dim n
  let m := blocks d
  have hm : 2 ≤ m := le_max_left .. 
  rcases s with ⟨i, _ | _⟩ | u | ⟨i,j⟩
  · change intervalAt (n+1) i.val = _
    simp [intervalAt, i.isLt, cell]
  · change intervalAt (n+1) (d+1+(0+m*i.val)) = _
    have hi : ¬d+1+(0+m*i.val) < d := by omega
    have hj : d+1+(0+m*i.val) ≠ d := by omega
    have h₃ : d+1+(0+m*i.val)-(d+1) = m*i.val := by omega
    simp only [intervalAt, ← show d = dim n from rfl, ← show m = blocks d from rfl, ite_eq_right hi, ite_eq_right hj, h₃]
    simp [Nat.mul_div_cancel_left _ (show 0<m by omega), cell]
  · change intervalAt (n+1) (d+u.val) = freshCell n u.val
    simp [intervalAt, d]
  · let r := 1+j.val
    have hr : r < m := by have := j.isLt; change _ < m - 1 at this; dsimp [r]; omega
    have hz : r ≠ 0 := by dsimp [r]; omega
    change intervalAt (n+1) (d+1+(r+m*i.val)) = freshCell n (1+(j.val+(m-1)*i.val))
    have h₁ : ¬d+1+(r+m*i.val) < d := by omega
    have h₂ : d+1+(r+m*i.val) ≠ d := by omega
    have h₃ : d+1+(r+m*i.val)-(d+1) = r+m*i.val := by omega
    simp only [intervalAt, ← show d = dim n from rfl, ← show m = blocks d from rfl,
      ite_eq_right h₁, ite_eq_right h₂, h₃, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ite_eq_right hz,
      Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hr, Nat.zero_add]
    congr 1
    dsimp [r]
    rw [Nat.mul_comm (m-1)]
    omega

private def inside (c : Cell) (x : ℝ) : Prop := c.left ≤ x ∧ x < c.right

private theorem cut_bounds (n : ℕ) : 0 ≤ cut n ∧ cut n < 1 := by
  have h : dyadic (n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨sub_nonneg.mpr h, sub_lt_self _ (dyadic_pos _)⟩

private theorem fresh_bounds (n : ℕ) (r : Fin (freshCount (dim n))) :
    cut n ≤ (freshCell n r).left ∧ (freshCell n r).left < (freshCell n r).right ∧
    (freshCell n r).right ≤ cut (n+1) := by
  have hw := (width_spec n).1
  have hr : (r:ℝ)+1 ≤ freshCount (dim n) := by exact_mod_cast r.isLt
  rw [fresh_eq]
  refine ⟨by dsimp; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hw.le], by dsimp; linarith, ?_⟩
  change cut n + _ * width n ≤ _
  rw [← (width_spec n).2.2]
  linarith [mul_le_mul_of_nonneg_right hr hw.le]

private theorem fresh_unique (n : ℕ) (x : ℝ) (hl : cut n ≤ x) (hu : x < cut (n+1)) :
    ∃! r : Fin (freshCount (dim n)), inside (freshCell n r) x := by
  let t := (x-cut n)/width n
  have hw := (width_spec n).1
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hw.le
  have ht' : t < freshCount (dim n) := (div_lt_iff₀ hw).2 (by linarith [(width_spec n).2.2])
  have criterion (r : Fin (freshCount (dim n))) :
      inside (freshCell n r) x ↔ (r:ℝ) ≤ t ∧ t < (r:ℝ)+1 := by
    rw [fresh_eq]
    change (_ ≤ _ ∧ _ < _) ↔ (_ ≤ _/_ ∧ _/_ < _)
    rw [le_div_iff₀ hw, div_lt_iff₀ hw]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht).2 ht'⟩, (criterion _).2 ⟨Nat.floor_le ht, Nat.lt_floor_add_one _⟩, ?_⟩
  intro r hr
  apply Fin.ext
  exact (Nat.floor_eq_iff (by positivity : 0 ≤ t)).2 (criterion r |>.mp hr) |>.symm

private theorem half_subset (c : Cell) (b : Bool) {x : ℝ} (hb : inside (c.half b) x)
    (hc : c.left < c.right) : inside c x := by
  cases b <;> simp [inside, Cell.half] at * <;> constructor <;> linarith [hb.1, hb.2]

private theorem half_unique (c : Cell) {x : ℝ} (hx : inside c x) :
    ∃! b : Bool, inside (c.half b) x := by
  obtain ⟨hl,hu⟩ := hx
  by_cases h : x < (c.left+c.right)/2
  · exact ⟨false, ⟨hl,h⟩, fun b hb => by cases b <;> first | rfl | exact False.elim (not_le.mpr h hb.1)⟩
  · exact ⟨true, ⟨le_of_not_gt h, hu⟩, fun b hb => by cases b <;> first | rfl | exact False.elim (h hb.2)⟩

private theorem partition (n : ℕ) :
    (∀ i, 0 ≤ (cell n i).left ∧ (cell n i).left < (cell n i).right ∧ (cell n i).right ≤ cut n) ∧
    ∀ x : ℝ, 0 ≤ x → x < cut n → ∃! i, inside (cell n i) x := by
  induction n with
  | zero =>
    constructor
    · intro i; norm_num [cell, intervalAt, cut, dyadic]
    · intro x hl hu
      change ∃! j : Fin 1, inside (cell 0 j) x
      exact ⟨0, ⟨hl, by norm_num [cut, dyadic, cell, intervalAt] at hu ⊢; linarith⟩, fun j _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let e := slotIndex (dim n)
    have hcut : cut n < cut (n+1) := by
      unfold cut
      rw [dyadic_succ (n+1)]
      linarith [dyadic_pos (n+1)]
    constructor
    · intro j
      obtain ⟨s,rfl⟩ := e.surjective j
      change 0 ≤ (cell (n+1) (slotIndex _ s)).left ∧ _
      rw [cell_slot]
      cases s with
      | inl p =>
        obtain ⟨i,b⟩ := p
        obtain ⟨h₁,h₂,h₃⟩ := ih.1 i
        cases b <;> simp only [Sum.elim_inl, Cell.half, Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨by linarith, by linarith, by linarith⟩
      | inr u =>
        obtain ⟨h₁,h₂,h₃⟩ := fresh_bounds n (freshRank _ u)
        exact ⟨(cut_bounds n).1.trans h₁, h₂, h₃⟩
    · intro x hl hu
      apply e.existsUnique_congr_right.mp
      by_cases hx : x < cut n
      · obtain ⟨i,hi,uniqueI⟩ := ih.2 x hl hx
        obtain ⟨b,hb,uniqueB⟩ := half_unique _ hi
        refine ⟨.inl (i,b), by simpa [e, cell_slot] using hb, ?_⟩
        rintro (⟨j,s⟩ | u) h
        · change inside (cell (n+1) (slotIndex _ _)) x at h
          rw [cell_slot] at h
          have hjs : inside ((cell n j).half s) x := h
          have hj := uniqueI j (half_subset _ _ hjs (ih.1 j).2.1)
          subst j
          rw [uniqueB s hjs]
        · have hf : inside (freshCell n (freshRank _ u)) x := by simpa [e, cell_slot] using h
          exact False.elim ((not_le.mpr hx) ((fresh_bounds n _).1.trans hf.1))
      · obtain ⟨r, hr, uniqueR⟩ := fresh_unique n x (le_of_not_gt hx) hu
        refine ⟨.inr ((freshRank _).symm r), by simpa [e, cell_slot] using hr, ?_⟩
        rintro (⟨i,b⟩ | u) h
        · have hh : inside ((cell n i).half b) x := by simpa [e, cell_slot] using h
          exact False.elim (hx ((half_subset _ _ hh (ih.1 i).2.1).2.trans_le (ih.1 i).2.2))
        · have hf : inside (freshCell n (freshRank _ u)) x := by simpa [e, cell_slot] using h
          exact congrArg Sum.inr ((freshRank _).eq_symm_apply.mpr (uniqueR _ hf))

/-- §3. The finite partition, its support, and its compatibility with the two coordinate copies. -/
theorem cells_spec (n : ℕ) :
    (∀ i, 0 ≤ (cell n i).left ∧ (cell n i).left < (cell n i).right ∧ (cell n i).right ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (cell n i).carrier (cell n j).carrier) ∧
    (⋃ i, (cell n i).carrier) = Subtype.val ⁻¹' Set.Ico 0 (1 - dyadic (n + 1)) ∧
    ∀ i, cell (n + 1) ((standardCopies (dim n)).minus i) = (cell n i).half false ∧
         cell (n + 1) ((standardCopies (dim n)).plus i) = (cell n i).half true := by
  obtain ⟨hb, hu⟩ := partition n
  refine ⟨fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.trans (cut_bounds n).2.le⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hc : (x:ℝ) < cut n := hxi.2.trans_le (hb i).2.2
    exact hij ((hu x x.2.1 hc).unique hxi hxj)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨i, hi⟩ => ⟨x.2.1, hi.2.trans_le (hb i).2.2⟩,
      fun h => (hu x h.1 h.2).exists⟩
  · intro i
    exact ⟨by simpa only [slot_minus, Sum.elim_inl] using cell_slot n (.inl (i,false)),
      by simpa only [slot_plus, Sum.elim_inl] using cell_slot n (.inl (i,true))⟩

/-- §3. The increasing supports exhaust the unit interval up to a null set. -/
theorem cells_full_measure : ∀ᵐ x ∂lebesgue, ∃ n i, x ∈ (cell n i).carrier := by
  filter_upwards [lebesgue.ae_ne (1 : unitInterval)] with x hx
  have hx' : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h => hx (Subtype.ext h))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx') (by norm_num : (2⁻¹ : ℝ) < 1)
  have hpow : (2⁻¹ : ℝ) ^ (k+1) ≤ (2⁻¹ : ℝ)^k := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ)) k]
  have h : x ∈ ⋃ i, (cell k i).carrier := by
    rw [(cells_spec k).2.2.1]
    exact ⟨x.2.1, by dsimp [dyadic]; linarith⟩
  exact ⟨k, Set.mem_iUnion.mp h⟩

theorem cell_volume (n : ℕ) (i : Fin (dim n)) :
    lebesgue.real (cell n i).carrier = (cell n i).length := by
  obtain ⟨hl, hm, hr⟩ := (cells_spec n).1 i
  let a : unitInterval := ⟨(cell n i).left, hl, hm.le.trans hr⟩
  let b : unitInterval := ⟨(cell n i).right, hl.trans hm.le, hr⟩
  change (volume (Set.Ico a b)).toReal = (cell n i).length
  rw [unitInterval.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hm.le)]
  rfl

theorem cell_length_pos (n : ℕ) (i : Fin (dim n)) : 0 < (cell n i).length :=
  sub_pos.mpr ((cells_spec n).1 i).2.1

end KomorebiLp.PositiveCompanion
