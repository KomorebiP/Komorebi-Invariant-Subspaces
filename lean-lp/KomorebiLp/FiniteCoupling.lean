import KomorebiLp.CyclicBasis
import KomorebiLp.GridShape
import KomorebiLp.MultiplierBlock
import KomorebiLp.UniformReach

/-! Upgrade a cyclic nilpotent block by sewing the ordered real multiplier. -/

namespace KomorebiLp.FiniteCoupling

open Module SlotOperators
open scoped ENNReal BigOperators Polynomial

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}

theorem sew_multiplier_of_bound (t : E →L[𝕜] E) (e : E) (b : Basis (Fin d) 𝕜 E)
    (hb : ∀ i, b i = (t ^ i.val) e) (hd : 0 < d) (ht : t ^ d = 0)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (m : MultiplierBlock.Multiplier (p := p) t d τ) :
    let N := m.N
    ∃ (S : Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E) (ε : 𝕜),
      ε ≠ 0 ∧ ‖S - replicate t‖ ≤ σ ∧ S ^ d = ε • m.Y ∧ S ^ (d * (N + 1)) = 0 ∧
      ∃ c : Basis (Fin (d * (N + 1))) 𝕜 (Slots p (Fin (N + 1)) E),
        ∀ i, c i = (S ^ i.val) (PiLp.single p 0 e) := by
  dsimp only
  let N := m.N
  let P := Slots p (Fin (N + 1)) E
  let q := (PiLp.continuousLinearEquiv p 𝕜 (fun _ : Fin (N + 1) => E)).toLinearEquiv
  let op : (P →L[𝕜] P) →+* End 𝕜 (Fin (N + 1) → E) :=
    q.conjRingEquiv.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  have hop (A : P →L[𝕜] P) (v : P) : op A (q v) = q (A v) := by
    change q (A (q.symm (q v))) = q (A v)
    rw [LinearEquiv.symm_apply_apply]
  let a (i j : Fin (N + 1)) := (m.entries i j).toLinearMap
  have hrow (v : Fin (N + 1) → E) (i : Fin (N + 1)) :
      op m.Y v i = ∑ j, a i j (v j) := by
    have he := congrFun (hop m.Y (q.symm v)) i
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.trans (m.row (q.symm v) i)
  have hbelow (i j : Fin (N + 1)) (h : j.val + 1 < i.val) : a i j = 0 := by
    have he := m.below i j (by omega)
    simp only [show j.val + 1 ≠ i.val by omega, ite_false] at he
    simp [a, he]
  have hsub (i j : Fin (N + 1)) (h : j.val + 1 = i.val) : a i j = (τ : 𝕜) • 1 := by
    have he := m.below i j (by omega)
    simp only [h, ite_true] at he
    simp [a, he]
  have hτ' : (τ : 𝕜) ≠ 0 := by exact_mod_cast hτ.ne'
  obtain ⟨g, hg⟩ := GridShape.grid_basis t.toLinearMap e b (fun i => by
      rw [hb, ← ContinuousLinearMap.toLinearMap_pow]; rfl)
    (op m.Y) a hrow hbelow hτ' hsub (Nat.succ_pos N)
  let c := g.map q.symm
  let X : P →L[𝕜] P := replicate t
  let first : P := PiLp.single p 0 e
  have hqfirst : q first = Pi.single (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) e := by
    ext i
    simp [first, q, PiLp.single_apply, Pi.single_apply]
  have hgrid (i : Fin d) (j : Fin (N + 1)) :
      c (i, j) = (X ^ i.val) ((m.Y ^ j.val) first) := by
    apply q.injective
    ext k
    change (q (q.symm (g (i, j)))) k = ((X ^ i.val) ((m.Y ^ j.val) first)) k
    rw [LinearEquiv.apply_symm_apply, hg, ← hqfirst, ← map_pow op m.Y,
      hop, ← ContinuousLinearMap.toLinearMap_pow]
    have hx : X ^ i.val = replicate (t ^ i.val) := (map_pow (replicate (p := p) (ι := Fin (N + 1))) t _).symm
    rw [hx, replicate_apply]
    rfl
  have hnil : X ^ d = 0 := by
    change (replicate t : P →L[𝕜] P) ^ d = 0
    rw [← map_pow, ht, map_zero]
  obtain ⟨S, ε, hε, hnear, hseam, hnilS, hcyclic⟩ :=
    Sewing.exists_small_cyclic_seam_of_commuting c hd X m.Y first m.commute hnil m.nilpotent hgrid hσ
  have hdim : Module.finrank 𝕜 P = d * (N + 1) := by
    rw [Module.finrank_eq_card_basis c, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b', hb'⟩ := CyclicBasis.exists_basis S first (Nat.mul_pos hd (Nat.succ_pos N)) hdim hnilS hcyclic
  exact ⟨S, ε, hε, hnear, hseam, hnilS, b', hb'⟩

theorem sew_multiplier (t : E →L[𝕜] E) (e : E) (b : Basis (Fin d) 𝕜 E)
    (hb : ∀ i, b i = (t ^ i.val) e) (hd : 0 < d) (ht : t ^ d = 0)
    {τ : ℝ} (hτ : 0 < τ) (m : MultiplierBlock.Multiplier (p := p) t d τ) :
    let N := m.N
    ∃ (S : Slots p (Fin (N + 1)) E →L[𝕜] Slots p (Fin (N + 1)) E) (ε : 𝕜),
      ε ≠ 0 ∧ ‖S - replicate t‖ ≤ τ ∧ S ^ d = ε • m.Y ∧ S ^ (d * (N + 1)) = 0 ∧
      ∃ c : Basis (Fin (d * (N + 1))) 𝕜 (Slots p (Fin (N + 1)) E),
        ∀ i, c i = (S ^ i.val) (PiLp.single p 0 e) :=
  sew_multiplier_of_bound t e b hb hd ht hτ hτ m

/-- The power used for finite separation kills the first component and the last slot. -/
theorem endpoint_annihilation (t : E →L[𝕜] E) (ht : t ^ d = 0)
    {τ : ℝ} (m : MultiplierBlock.Multiplier (p := p) t d τ)
    (S : Slots p (Fin (m.N + 1)) E →L[𝕜] Slots p (Fin (m.N + 1)) E)
    (ε : 𝕜) (hseam : S ^ d = ε • m.Y) :
    (∀ v, (S ^ (d * d)) v 0 = 0) ∧
    (∀ v : E, (S ^ (d * d)) (PiLp.single p (Fin.last m.N) v) = 0) := by
  have hfirst (k : ℕ) (v : Slots p (Fin (m.N + 1)) E) :
      (m.Y ^ k) v 0 = ((-t) ^ k) (v 0) := by
    induction k with
    | zero => simp [one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, m.first, ih]
      rfl
  have hlast (k : ℕ) (v : E) : (m.Y ^ k) (PiLp.single p (Fin.last m.N) v) =
      PiLp.single p (Fin.last m.N) ((t ^ k) v) := by
    induction k with
    | zero => simp [one_apply_eq_self]
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, m.last]
  have hy : S ^ (d * d) = ε ^ d • m.Y ^ d := by
    let A := Slots p (Fin (m.N + 1)) E →L[𝕜] Slots p (Fin (m.N + 1)) E
    have he (r : 𝕜) (U : A) : r • U = (algebraMap 𝕜 A r) * U := Algebra.smul_def r U
    rw [pow_mul, hseam, he ε m.Y, he (ε ^ d) (m.Y ^ d), map_pow]
    have hc : Commute (algebraMap 𝕜 A ε) m.Y := Algebra.commutes ε m.Y
    exact hc.mul_pow d
  have hneg : (-t) ^ d = 0 := by rw [neg_pow, ht, mul_zero]
  constructor
  · intro v
    rw [hy, smul_apply, PiLp.smul_apply, hfirst, hneg, zero_apply, smul_zero]
  · intro v
    rw [hy, smul_apply, hlast, ht, zero_apply]
    simp

noncomputable def insert (i : Fin (N + 1)) : E →L[𝕜] Slots p (Fin (N + 1)) E :=
  (PiLp.continuousLinearEquiv p 𝕜 (fun _ : Fin (N + 1) => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single 𝕜 (fun _ : Fin (N + 1) => E) i)

/-- The sewn finite block has a uniform separation margin for its two endpoint tests. -/
theorem reach_multiplier (t : E →L[𝕜] E) (ht : t ^ d = 0) (hd : 0 < d)
    {τ : ℝ} (m : MultiplierBlock.Multiplier (p := p) t d τ)
    (S : Slots p (Fin (m.N + 1)) E →L[𝕜] Slots p (Fin (m.N + 1)) E)
    (ε : 𝕜) (hseam : S ^ d = ε • m.Y) (hnil : S ^ (d * (m.N + 1)) = 0)
    (e : E) (b : Basis (Fin (d * (m.N + 1))) 𝕜 (Slots p (Fin (m.N + 1)) E))
    (hb : ∀ i, b i = (S ^ i.val) (PiLp.single p 0 e)) (B η : ℝ) (hη : 0 < η) :
    ∃ μ > (0 : ℝ), ∀ (v : Slots p (Fin (m.N + 1)) E)
      (φ : Slots p (Fin (m.N + 1)) E →L[𝕜] 𝕜), ‖v‖ ≤ B → ‖φ‖ ≤ B →
      η ≤ ‖v 0‖ → η ≤ ‖φ.comp (insert (Fin.last m.N))‖ →
      ∃ r : 𝕜[X], ‖Polynomial.aeval S (Polynomial.X ^ 2 * r)‖ ≤ 1 ∧
        μ ≤ RCLike.re (φ (Polynomial.aeval S (Polynomial.X ^ 2 * r) v)) := by
  let : FiniteDimensional 𝕜 (Slots p (Fin (m.N + 1)) E) := b.finiteDimensional_of_finite
  have hs := endpoint_annihilation t ht m S ε hseam
  have hdim : 2 * (d * d) + 1 ≤ d * (m.N + 1) := by
    have hmul := Nat.mul_le_mul_right d m.enough
    rw [Nat.mul_add, mul_comm d m.N, mul_one]
    nlinarith
  exact UniformReach.endpoint_margin S hnil hdim (PiLp.single p 0 e) b hb
    (PiLp.proj p (fun _ : Fin (m.N + 1) => E) 0) (insert (Fin.last m.N)) hs.1 hs.2 B η hη

/-- One finite successor, including the basis and uniform endpoint pairing needed at the next stage. -/
theorem exists_coupled_successor (hp : p ≠ ⊤) (t : E →L[𝕜] E) (e : E)
    (b : Basis (Fin d) 𝕜 E) (hb : ∀ i, b i = (t ^ i.val) e) (hd : 0 < d)
    (ht : t ^ d = 0) {τ : ℝ} (hτ : 0 < τ) (hbudget : ‖t‖ + τ ≤ 1) :
    ∃ (m : MultiplierBlock.Multiplier (p := p) t d τ)
      (S : Slots p (Fin (m.N + 1)) E →L[𝕜] Slots p (Fin (m.N + 1)) E) (ε : 𝕜),
      ‖S‖ ≤ 1 ∧ ‖S - replicate t‖ ≤ τ ∧ ε ≠ 0 ∧ S ^ d = ε • m.Y ∧
      S ^ (d * (m.N + 1)) = 0 ∧
      (∃ c : Basis (Fin (d * (m.N + 1))) 𝕜 (Slots p (Fin (m.N + 1)) E),
        ∀ i, c i = (S ^ i.val) (PiLp.single p 0 e)) ∧
      ∀ (B η : ℝ), 0 < η → ∃ μ > (0 : ℝ),
        ∀ (v : Slots p (Fin (m.N + 1)) E) (φ : Slots p (Fin (m.N + 1)) E →L[𝕜] 𝕜),
          ‖v‖ ≤ B → ‖φ‖ ≤ B → η ≤ ‖v 0‖ → η ≤ ‖φ.comp (insert (Fin.last m.N))‖ →
          ∃ r : 𝕜[X], ‖Polynomial.aeval S (Polynomial.X ^ 2 * r)‖ ≤ 1 ∧
            μ ≤ RCLike.re (φ (Polynomial.aeval S (Polynomial.X ^ 2 * r) v)) := by
  obtain ⟨m⟩ := MultiplierBlock.exists_multiplier (p := p) hp t ht hd (by linarith) hτ
  obtain ⟨S, ε, hε, hnear, hseam, hnil, c, hc⟩ := sew_multiplier t e b hb hd ht hτ m
  let X : Slots p (Fin (m.N + 1)) E →L[𝕜] Slots p (Fin (m.N + 1)) E := replicate t
  have hX : ‖X‖ ≤ ‖t‖ := norm_replicate_le hp t
  have hs : ‖S - X‖ ≤ τ := hnear
  have hS := norm_add_le (S - X) X
  rw [sub_add_cancel] at hS
  exact ⟨m, S, ε, by linarith, hnear, hε, hseam, hnil, ⟨c, hc⟩,
    reach_multiplier t ht hd m S ε hseam hnil e c hc⟩

end KomorebiLp.FiniteCoupling
