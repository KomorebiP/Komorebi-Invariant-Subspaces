module
public import Resolvent
@[expose] public section

noncomputable section
namespace TQ
set_option maxHeartbeats 900000

/-- Two nonzero rows are simultaneously nonzero somewhere, even on the
common core. The proof does not use a completion or a choice of norm. -/
theorem avoid_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b : V →ₗ[ℂ] ℂ) (ha : ∃ u, a u ≠ 0) (hb : ∃ w, b w ≠ 0) :
    ∃ v, a v ≠ 0 ∧ b v ≠ 0 := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨w,hw⟩ := hb
  by_cases e : b u = 0
  · by_cases f : a w = 0
    · exact ⟨u+w, by simpa only [map_add,f,add_zero] using hu,
        by simpa only [map_add,e,zero_add] using hw⟩
    · exact ⟨w,f,hw⟩
  · exact ⟨u,hu,e⟩

/-- Choose the auxiliary row and vector before choosing any ambient space.
Here B pairs rows in H with vectors in D. The last scalar is b(R v). -/
theorem common_parameters {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup H] [Module ℂ H] (B : H →ₗ[ℂ] D →ₗ[ℂ] ℂ)
    (x y : D) (a b : H) (hx : ∃ h, B h x ≠ 0) (hy : ∃ h, B h y ≠ 0)
    (ha : ∃ v, B a v ≠ 0) (hb : ∃ v, B b v ≠ 0) :
    ∃ h v, B h x ≠ 0 ∧ B h y ≠ 0 ∧ B a v ≠ 0 ∧
      B b v + B h v / B h x * (B b y - B b x) ≠ 0 := by
  obtain ⟨h,h₁,h₂⟩ := avoid_two (B.flip x) (B.flip y) hx hy
  change B h x ≠ 0 at h₁
  change B h y ≠ 0 at h₂
  let c := B b + ((B b y - B b x) / B h x) • B h
  have eval (w : D) : c w = B b w + B h w / B h x * (B b y - B b x) := by
    change B b w + ((B b y - B b x) / B h x) * B h w = _
    ring
  have hc : ∃ w, c w ≠ 0 := by
    by_contra! hzero
    have ex := hzero x
    rw [eval,div_self h₁,one_mul] at ex
    have by0 : B b y = 0 := by linear_combination ex
    have ey := hzero y
    rw [eval,by0,zero_add] at ey
    have bx0 : B b x = 0 := by
      have hdiff := (mul_eq_zero.mp ey).resolve_left (div_ne_zero h₂ h₁)
      exact neg_eq_zero.mp (by simpa only [zero_sub] using hdiff)
    obtain ⟨w,hw⟩ := hb
    exact hw (by simpa only [eval,by0,bx0,sub_self,mul_zero,add_zero] using hzero w)
  obtain ⟨v,hv,hv'⟩ := avoid_two (B a) c ha hc
  exact ⟨h,v,h₁,h₂,hv, (eval v) ▸ hv'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The first change of variables sends x to y. -/
def moveVector (x y : E) (h : E →L[ℂ] ℂ) : Op E :=
  1 - (h x)⁻¹ • h.smulRight (x - y)

theorem moveVector_apply (x y w : E) (h : E →L[ℂ] ℂ) :
    moveVector x y h w = w + (h w / h x) • (y - x) := by
  change w - (h x)⁻¹ • (h w • (x - y)) = _
  rw [smul_smul,div_eq_mul_inv,mul_comm (h w),← neg_sub x y,smul_neg,sub_eq_add_neg]

/-- The second change fixes x and aligns the rows. The four scalar
inequalities are exactly those established in common_parameters. -/
theorem align_pair (x y v : E) (a b h : E →L[ℂ] ℂ)
    (pair : a x = b y) (hx : h x ≠ 0) (hy : h y ≠ 0) (ha : a v ≠ 0)
    (hb : b v + h v / h x * (b y - b x) ≠ 0) :
    ∃ S : Op E, IsUnit S ∧ S x = y ∧ (∀ w, b (S w) = a w) ∧
      S * a.smulRight x = b.smulRight y * S ∧
      (∀ w, S w = moveVector x y h
        (w + ((a w - b (moveVector x y h w)) / b (moveVector x y h v)) • v)) := by
  let R := moveVector x y h
  have rx : R x = y := by
    dsimp only [R]
    rw [moveVector_apply,div_self hx,one_smul]
    abel
  have ru : IsUnit R := by
    apply (rank_one_unit (x-y) h (h x)⁻¹).mpr
    rw [map_sub]
    intro bad
    apply hy
    field_simp at bad
    linear_combination -bad
  let c := b.comp R
  have cv : c v ≠ 0 := by
    change b (moveVector x y h v) ≠ 0
    rwa [moveVector_apply,map_add,map_smul,smul_eq_mul,map_sub]
  let Q : Op E := 1 - (c v)⁻¹ • (c-a).smulRight v
  have qu : IsUnit Q := by
    apply (rank_one_unit v (c-a) (c v)⁻¹).mpr
    change (c v)⁻¹ * (c v - a v) ≠ 1
    intro bad
    apply ha
    field_simp at bad
    linear_combination -bad
  have q (w : E) : Q w = w + ((a w - c w) / c v) • v := by
    change w - (c v)⁻¹ • ((c w - a w) • v) = _
    rw [smul_smul,div_eq_mul_inv,← neg_sub (c w) (a w),neg_mul,neg_smul,
      mul_comm (c v)⁻¹,sub_eq_add_neg]
  have qx : Q x = x := by
    have cx : c x = a x := by change b (R x) = _; rw [rx,pair]
    rw [q,cx,sub_self,zero_div,zero_smul,add_zero]
  have row (w : E) : b ((R * Q) w) = a w := by
    change c (Q w) = _
    rw [q,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ cv]
    abel
  refine ⟨R * Q, ru.mul qu, ?_, row, ?_, ?_⟩
  · change R (Q x) = _
    rw [qx,rx]
  · ext w
    change (R * Q) (a w • x) = b ((R * Q) w) • y
    rw [map_smul,row]
    change a w • R (Q x) = _
    rw [qx,rx]
  · intro w
    change R (Q w) = R (w + ((a w - c w) / c v) • v)
    rw [q]
end TQ
end
