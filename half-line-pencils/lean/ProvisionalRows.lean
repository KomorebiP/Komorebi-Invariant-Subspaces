module
public import FlagRecovery
public import RowCorrection
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 220000
namespace Correction
variable {P : ℕ × ℕ → ℂ} {m : ℕ → ℂ} {η ρ β : ℝ} {d : ℕ}

/-- The full convolution before subtracting the comparison row.
The index of m is the moment index plus one. -/
def raw (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (η ρ : ℝ)
    (d j i : ℕ) (z : ℕ × ℕ) : ℂ :=
  if z.1*d ≤ j*d+i+z.2+1 then
    P z * (((η * ρ^d)^z.1 / (η * ρ^d)^j : ℝ) : ℂ) * m (idx d j i z.1 z.2)
  else 0

def comp (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (d j i k : ℕ) : ℂ :=
  if i+k < d then P (j,k) * m (i+k+1) else 0

def window (a d j i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (j*d+i+2)).biUnion fun l =>
    (Finset.range (l*a+1)).image (fun k => (l,k))

/-- The degree restriction and d > a make the convolution finite. -/
theorem raw_support {a : ℕ} (hd : a < d)
    (deg : ∀ l k, l*a < k → P (l,k) = 0) (j i : ℕ) (z : ℕ × ℕ)
    (out : z ∉ window a d j i) : raw P m η ρ d j i z = 0 := by
  obtain ⟨l,k⟩ := z
  by_cases hk : l*a < k
  · simp [raw,deg l k hk]
  have hn : ¬ l*d ≤ j*d+i+k+1 := by
    intro h
    have e := Nat.mul_le_mul_left l (show a+1 ≤ d by omega)
    rw [Nat.mul_add,Nat.mul_one] at e
    apply out
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩⟩
  simp [raw,hn]

theorem remove_diagonal (hη : 0 < η) (hρ : 0 < ρ)
    (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (d j i : ℕ) (z : ℕ × ℕ) :
    term P m η ρ d j i z =
      raw P m η ρ d j i z - if z.1 = j then comp P m d j i z.2 else 0 := by
  obtain ⟨l,k⟩ := z
  by_cases e : l = j
  · subst l
    have h : j*d ≤ j*d+i+k+1 := by omega
    have hidx : idx d j i j k = i+k+1 := by unfold idx; omega
    by_cases ht : i+k < d
    · simp [term,active,raw,h,hidx,comp,ht,not_le.mpr ht,div_self (by positivity :
        (η*ρ^d)^j ≠ 0)]
    · simp [term,active,raw,h,comp,ht,le_of_not_gt ht]
  · simp [term,active,raw,e]

/-- Difference of the two finite sums in the paper. -/
def delta (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) (η ρ : ℝ) (a d j i : ℕ) :=
  (∑ z ∈ window a d j i, raw P m η ρ d j i z) -
    ∑ k ∈ Finset.range (j*a+1), comp P m d j i k

theorem delta_eq (hη : 0 < η) (hρ : 0 < ρ) {a : ℕ} (hd : a < d)
    (P : ℕ × ℕ → ℂ) (m : ℕ → ℂ) :
    delta P m η ρ a d = err P m η ρ d (window a d) := by
  funext j i
  unfold delta err
  simp_rw [remove_diagonal hη hρ,Finset.sum_sub_distrib]
  congr 1
  let f : ℕ × ℕ → ℂ := fun z => if z.1 = j then comp P m d j i z.2 else 0
  let g := fun k : ℕ => (j,k)
  have hj := Nat.le_mul_of_pos_right j (by omega : 0 < d)
  calc
    _ = ∑ z ∈ (Finset.range (j*a+1)).image g, f z := by
      rw [Finset.sum_image (show Set.InjOn g _ from fun x _ y _ h => congrArg Prod.snd h)]
      simp [f,g]
    _ = _ := by
      refine Finset.sum_subset ?_ ?_
      · intro z hz
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),hz⟩
      · intro z hz out
        obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
        have ne : l ≠ j := by
          intro e
          subst l
          exact out (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
        simp [f,ne]

/-- Apply the coordinate estimate (4.6) and the lower bound on the
provisional products. The dimension and the row space may depend on d.
Only the constants C, D and K are fixed before choosing η and d. -/
theorem choose_rows {C D K R κ η₀ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hC : 0 ≤ C) (hD : 0 < D) (hK : 0 < K) (hβ : 0 < β) (hρ : 0 < ρ)
    (hr : ρ ≤ R/2) (hk : 0 < κ) (h0 : 0 < η₀) (a : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
      ∀ᶠ d in atTop, a < d ∧
        ∀ (P : ℕ × ℕ → ℂ), (∀ l k, ‖P (l,k)‖ ≤ C*(β/2)^l/R^k) →
        ∀ (W : ℕ → ℝ), (∀ j, 1 / W j ≤ K / β^j) →
        ∀ {E : Type} [NormedAddCommGroup E] (v : ℕ → E),
          (∀ j, ‖v j‖ ≤ D * ∑ i ∈ Finset.range d,
            ‖delta P (Jet.coeffAt f) η ρ a d j i‖ / ρ^i / W j) →
          Summable (fun j => ‖v j‖) ∧ (∑' j, ‖v j‖) < κ := by
  obtain ⟨η,hη,hη₀,hq,h⟩ := choose hf hC hβ hρ hr
    (div_pos hk (mul_pos hD hK)) h0
  refine ⟨η,hη,hη₀,hq,?_⟩
  filter_upwards [h,eventually_gt_atTop a] with d hh hd
  refine ⟨hd,?_⟩
  intro P hP W product E inst v hrow
  let Δ := delta P (Jet.coeffAt f) η ρ a d
  have hΔ := hh P hP (window a d)
  rw [← delta_eq hη hρ hd] at hΔ
  obtain ⟨sm,small⟩ := hΔ
  have le (j) : ‖v j‖ ≤ D*K * cost Δ β ρ d j := by
    refine (hrow j).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD.le
    rw [cost,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ‖Δ j i‖ / ρ^i / W j ≤ _
    calc
      _ = ‖Δ j i‖ / ρ^i * (1 / W j) := by ring
      _ ≤ ‖Δ j i‖ / ρ^i * (K / β^j) :=
        mul_le_mul_of_nonneg_left (product j) (by positivity)
      _ = _ := by field_simp
  have sc := sm.mul_left (D*K)
  have sv := Summable.of_nonneg_of_le (fun j => norm_nonneg (v j)) le sc
  refine ⟨sv,(sv.tsum_le_tsum le sc).trans_lt ?_⟩
  rw [tsum_mul_left]
  exact (lt_div_iff₀' (mul_pos hD hK)).mp small

open Shift

/-- Superexponential decay for the provisional rows, with d now fixed.
The function f in this step is the *new* negative determinant. -/

theorem entire_rows {f : ℂ → ℂ} {E : Type*} [NormedAddCommGroup E]
    {D K ε : ℝ} (hf : Differentiable ℂ f) (hd : 0 < d)
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : 0 < ε) (hD : 0 < D) (hK : 0 < K)
    (w : ℕ → ℝ) (prod : ∀ j, 1 / product w j ≤ K / β^j)
    (v : ℕ → E)
    (hrow : ∀ j, ‖v j‖ ≤ D * ∑ i ∈ Finset.range d,
      ‖Jet.coeffAt f (j*d+i+1)‖ / ρ^i / ε^j / product w j)
    (z : ℂ) : Summable (fun j => z^(j+1)*(‖v j‖:ℂ)) := by
  let R := max 1 (‖z‖/(ε*β))
  have h₁ : 1 ≤ R := le_max_left _ _
  have h₂ : ‖z‖/(ε*β) ≤ R := le_max_right _ _
  have ht : HasSum (fun k => (R:ℂ)^k * Jet.coeffAt f k) (f R) := by
    refine (Complex.hasSum_taylorSeries_of_entire hf 0 (R:ℂ)).congr_fun ?_
    intro k
    dsimp only [Jet.coeffAt]
    rw [smul_eq_mul,smul_eq_mul,sub_zero]
    ring
  have hs : Summable (fun k => R^k * ‖Jet.coeffAt f k‖) := by
    simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R)] using ht.summable.norm
  let b (i j : ℕ) := R^(j*d+i+1) * ‖Jet.coeffAt f (j*d+i+1)‖ / ρ^i
  have sb (i) : Summable (b i) := by
    have inj : Function.Injective (fun j => j*d+i+1) := by
      intro j k h
      exact Nat.eq_of_mul_eq_mul_right hd (by simpa using h)
    exact (hs.comp_injective inj).div_const _
  have hsum : Summable (fun j => ∑ i ∈ Finset.range d, b i j) :=
    summable_sum fun i _ => sb i
  refine Summable.of_norm_bounded (hsum.mul_left (‖z‖ * D * K)) ?_
  intro j
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,pow_succ]
  apply (mul_le_mul_of_nonneg_left (hrow j) (by positivity)).trans
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpow : (‖z‖/(ε*β))^j ≤ R^(j*d+i+1) :=
    (pow_le_pow_left₀ (by positivity) h₂ j).trans
      (pow_le_pow_right₀ h₁ (by have := Nat.le_mul_of_pos_right j hd;omega))
  let c := ‖Jet.coeffAt f (j*d+i+1)‖
  calc
    _ = ‖z‖^j * ‖z‖ * D * (c / ρ^i / ε^j) * (1 / product w j) := by
      unfold c
      ring
    _ ≤ ‖z‖^j * ‖z‖ * D * (c / ρ^i / ε^j) * (K / β^j) :=
      mul_le_mul_of_nonneg_left (prod j) (by unfold c; positivity)
    _ = ‖z‖ * D * K * ((‖z‖/(ε*β))^j * c / ρ^i) := by
      rw [div_pow,mul_pow]
      field_simp
    _ ≤ _ := by
      change _ ≤ ‖z‖ * D * K * (R^(j*d+i+1) * c / ρ^i)
      have hc : 0 ≤ c := norm_nonneg _
      gcongr

theorem provisional_product {w : ℕ → ℝ} (hβ : 0 < β)
    (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, 1 / product w j ≤ K / β^j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  let r := fun j => β^j / product w j
  have hprod (i) : 0 < product w i := Finset.prod_pos (fun k _ => hw k)
  have hp (j) : 0 < r j := div_pos (by positivity) (hprod j)
  let K := ∑ j ∈ Finset.range (N+1), r j
  have early (j) (h : j ≤ N) : r j ≤ K :=
    Finset.single_le_sum (f := r) (fun k _ => (hp k).le)
      (Finset.mem_range.mpr (by omega : j < N+1))
  refine ⟨K,(hp N).trans_le (early N le_rfl),?_⟩
  intro j
  rw [le_div_iff₀ (by positivity),one_div,inv_mul_eq_div]
  change r j ≤ _
  induction j with
  | zero => exact early _ (Nat.zero_le _)
  | succ j ih =>
    by_cases h : j < N
    · exact early _ h
    have eq : r (j+1) = r j := by
      unfold r product
      rw [Finset.prod_range_succ,pow_succ,hN j (by omega),mul_div_mul_right _ _ hβ.ne']
    exact eq.le.trans ih

/-- Obtain the late weights directly from the new Taylor series and
the row estimate, with exact equality on the weighted coordinates. -/
theorem replace_rows {f : ℂ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D ε κ : ℝ} (hf : Differentiable ℂ f) (hd : 0 < d)
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : 0 < ε) (hD : 0 < D)
    (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    (v : ℕ → E)
    (hrow : ∀ j, ‖v j‖ ≤ D * ∑ i ∈ Finset.range d,
      ‖Jet.coeffAt f (j*d+i+1)‖ / ρ^i / ε^j / product w j)
    (start : ℕ) (hk : 0 < κ) :
    ∃ N ≥ start, ∃ (u : ℕ → ℝ) (g : ℕ → E),
      Tendsto u atTop (𝓝 0) ∧ (∀ i, 0 < u i ∧ u i ≤ w i) ∧
      (∀ i < N, u i = w i ∧ g i = v i) ∧
      (∀ i ≥ N, u i = β * weights (fun k => (‖v k‖:ℂ)) i) ∧
      (∀ i, product u i • g i = product w i • v i) ∧
      Summable (fun i => ‖g i - v i‖) ∧ (∑' i, ‖g i-v i‖) < κ := by
  obtain ⟨K,hK,hp⟩ := provisional_product hβ hw ev
  exact TailWeights.replace v (entire_rows hf hd hβ hρ hε hD hK w hp v hrow) w hw ev start hk

open MatchSpace Orbit Separation
open scoped Polynomial

/-- The same late adjustment preserves the weighted rows and supplies
the shift profile for (4.4). The change of basis and the two estimates
from (4.5) are inputs, independent of how late the change starts. -/
theorem separate_rows {f : ℂ → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D ε κ : ℝ} (hf : Differentiable ℂ f) (hd : 0 < d)
    (hβ : 0 < β) (hρ : 0 < ρ) (hε : 0 < ε) (hD : 0 < D)
    (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (ev : ∀ᶠ i in atTop, w i = β)
    (v : ℕ → E)
    (hrow : ∀ j, ‖v j‖ ≤ D * ∑ i ∈ Finset.range d,
      ‖Jet.coeffAt f (j*d+i+1)‖ / ρ^i / ε^j / product w j)
    (start : ℕ) (hk : 0 < κ)
    {b M : ℝ} {L : ℕ} {s t : Finset ℕ} (hM : 0 < M) (hb : 0 < b)
    (P U V : Rows) (hu : U.linear * P.linear = 1) (hV : ∀ i j, V.A i j = P.A j i)
    (front : Flag U (Set.Iio L)) (back : Flag V (Set.Ici (L+d)))
    (hfront : ∀ i ∈ s, front.leakage i * front.H.cap < b/(2*M))
    (hback : ∀ j ∈ t, back.leakage j * back.H.cap < b/(2*M)) :
    ∃ N ≥ start, ∃ (u : ℕ → ℝ) (g : ℕ → E),
      Tendsto u atTop (𝓝 0) ∧ (∀ i, 0 < u i ∧ u i ≤ w i) ∧
      (∀ i < N, u i = w i ∧ g i = v i) ∧
      (∀ i ≥ N, u i = β * weights (fun k => (‖v k‖:ℂ)) i) ∧
      (∀ i, product u i • g i = product w i • v i) ∧
      Summable (fun i => ‖g i - v i‖) ∧ (∑' i, ‖g i-v i‖) < κ ∧
      let S := model P U (fun i => ε * u i) d
      ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧
        (∀ q ∈ test, Polynomial.X^d ∣ q ∧
          Contractive (Polynomial.aeval S q) ∧ Endpoints (Polynomial.aeval S q)) ∧
        ∀ z ∈ admissible s t b M, ∃ q ∈ test,
          Summable (fun j => Polynomial.aeval S q z.1 j * z.2 j) ∧
          μ ≤ (bilinear (Polynomial.aeval S q z.1) z.2).re := by
  obtain ⟨N,hN,u,g,lim,pos,early,late,preserve,sm,small⟩ :=
    replace_rows hf hd hβ hρ hε hD w hw ev v hrow start hk
  refine ⟨N,hN,u,g,lim,pos,early,late,preserve,sm,small,?_⟩
  let m := fun k => (‖v k‖:ℂ)
  obtain ⟨K,hK,hp⟩ := provisional_product hβ hw ev
  have hm : Tendsto (root m) atTop (𝓝 0) :=
    decay (entire_rows hf hd hβ hρ hε hD hK w hp v hrow)
  have eq : (fun i => ε * u i) =ᶠ[atTop] weight (envelope m) (ε*β) := by
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [late i hi,weights,weight]
    simp only [m,mul_assoc]
  exact separate_of_flags hd (profile_envelope hm) (mul_pos hε hβ)
    (fun i => mul_pos hε (pos i).1) eq hM hb P U V hu hV front back hfront hback

end Correction
end TQ
end
