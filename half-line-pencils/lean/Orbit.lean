module
public import TailWeights
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace Orbit

/-- All initial sums of the absolute correlations, uniformly over translates. -/
def Tested (x y : ℕ → ℝ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ n ≥ N, ∀ m, ∑ j ∈ Finset.range m, x j * y (n+j) ≤ C

variable {x y w : ℕ → ℝ} {V C : ℝ} {N : ℕ}

theorem part {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ m, ∑ j ∈ Finset.range m, f j ≤ C) (n m : ℕ) :
    ∑ j ∈ Finset.range m, f (n+j) ≤ C := by
  have h' := h (n+m)
  rw [Finset.sum_range_add] at h'
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => hf _))).trans h'

/-- Finite-sum dual estimate for the off-diagonal kernel. The term at n
pays for long jumps. The term at k pays for short jumps. -/
theorem shrink (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hv : ∀ i, x i ≤ V) (hp : 0 < V) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ m, ∑ k ∈ Finset.range m, w k ≤ 1/(4*V))
    (hc : 0 ≤ C) (h : Tested x y N C)
    (step : ∀ n ≥ N, ∀ m, ∃ r, ∀ j < m,
      y (n+j) ≤ (∑ k ∈ Finset.range r, (w k + w (n+j)) * (x (k+1) * y (n+j+(k+1)))) +
        C / (4 * V * (m+1))) :
    Tested x y N (3/4*C) := by
  intro n hn m
  obtain ⟨r,hr⟩ := step n hn m
  let ε := C / (4 * V * (m+1))
  have lm (j) (hj : j ∈ Finset.range m) : x j * y (n+j) ≤
      (∑ k ∈ Finset.range r, w k * V * (x j * y (n+(k+1)+j))) +
      w (n+j) * V * C + V * ε := by
    have hj' := hr j (Finset.mem_range.mp hj)
    have bound : ∑ k ∈ Finset.range r, x (k+1) * y (n+j+(k+1)) ≤ C := by
      simpa only [Nat.add_comm 1] using
        part (f := fun k => x k * y (n+j+k)) (fun k => mul_nonneg (hx _) (hy _))
          (h (n+j) (by omega)) 1 r
    apply (mul_le_mul_of_nonneg_left hj' (hx j)).trans
    rw [mul_add,Finset.mul_sum]
    apply add_le_add _ (mul_le_mul_of_nonneg_right (hv j) (show 0 ≤ ε by unfold ε;positivity))
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound
      (mul_nonneg (hw (n+j)) hp.le)))
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [add_mul,mul_add,show n+j+(k+1) = n+(k+1)+j by omega]
    have := hx j
    have := hx (k+1)
    have := hw k
    have := hw (n+j)
    have := hy (n+(k+1)+j)
    apply add_le_add
    · calc
        _ = w k * x (k+1) * (x j * y (n+(k+1)+j)) := by ring
        _ ≤ _ := by gcongr;exact hv _
    · calc
        _ = w (n+j) * x j * (x (k+1) * y (n+(k+1)+j)) := by ring
        _ ≤ _ := by gcongr;exact hv _
  apply (Finset.sum_le_sum lm).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm]
  have short : (∑ k ∈ Finset.range r, ∑ j ∈ Finset.range m,
      w k * V * (x j * y (n+(k+1)+j))) ≤ C/4 := by
    calc
      _ ≤ ∑ k ∈ Finset.range r, w k * V * C := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h _ (by omega) _) (mul_nonneg (hw _) hp.le)
      _ ≤ 1/(4*V) * V * C := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        gcongr; exact hs _
      _ = _ := by field_simp
  have long : (∑ j ∈ Finset.range m, w (n+j) * V * C) ≤ C/4 := by
    rw [← Finset.sum_mul,← Finset.sum_mul]
    calc
      _ ≤ 1/(4*V) * V * C := by gcongr;exact part hw hs _ _
      _ = _ := by field_simp
  have sm : (∑ _j ∈ Finset.range m, V * ε) ≤ C/4 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ε]
    field_simp
    linarith
  linarith


/-- A vanishing criterion on the late tail. Correlations need only be
bounded, not uniformly summable in the translation variable. -/
theorem vanishes (hx : ∀ i, 0 ≤ x i) (h0 : x 0 = 1) (hy : ∀ i, 0 ≤ y i)
    (hv : ∀ i, x i ≤ V) (hp : 0 < V) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ m, ∑ k ∈ Finset.range m, w k ≤ 1/(4*V))
    (hc : 0 < C) (h : Tested x y N C)
    (step : ∀ n ≥ N, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      y n ≤ (∑ k ∈ Finset.range r, (w k + w n) * (x (k+1) * y (n+(k+1)))) + ε) :
    ∀ n ≥ N, y n = 0 := by
  have it (l : ℕ) : Tested x y N ((3/4)^l*C) := by
    induction l with
    | zero => simpa using h
    | succ l ih =>
      rw [pow_succ',mul_assoc]
      apply shrink hx hy hv hp hw hs (by positivity) ih
      intro n hn m
      let ε := (3/4)^l*C / (4*V*(m+1))
      have he : 0 < ε := by unfold ε; positivity
      have common := (eventually_all_finset (Finset.range m)
        (p := fun j r => y (n+j) ≤ (∑ k ∈ Finset.range r,
          (w k + w (n+j)) * (x (k+1)*y (n+j+(k+1)))) + ε)).mpr
        (fun j _ => step (n+j) (by omega) ε he)
      obtain ⟨r,hr⟩ := common.exists
      exact ⟨r,fun j hj => hr j (Finset.mem_range.mpr hj)⟩
  intro n hn
  have lim : Tendsto (fun l : ℕ => (3/4:ℝ)^l*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num)).mul_const C
  exact le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun l => by
    simpa [h0] using it l n hn 1)) (hy n)

/-- A positive diagonal change makes the norm of each strictly
positive offset arbitrarily small on late translates. -/
def Small (R : ℕ → ℕ → ℝ) : Prop :=
  ∀ V : ℝ, 0 < V → ∃ (d w : ℕ → ℝ) (a : ℝ) (N : ℕ), 0 < a ∧
    (∀ n, a ≤ d n) ∧ (∀ k, 0 ≤ w k) ∧
    (∀ m, ∑ k ∈ Finset.range m, w k ≤ 1/(4*V)) ∧
    ∀ n ≥ N, ∀ k, R n (k+1) * d (n+(k+1)) ≤ (w k + w n) * d n

/-- Normalized columns with diagonal one, paired with a sequence y.
The sums are in increasing order, with no exchange of infinite sums. -/
def Kills (R : ℕ → ℕ → ℝ) (x y : ℕ → ℂ) (start : ℕ) : Prop :=
  ∀ n ≥ start, Tendsto (fun m => ∑ k ∈ Finset.range m,
    (R n (k+1) : ℂ) * x (k+1) * y (n+(k+1))) atTop (𝓝 (-y n))

variable {R : ℕ → ℕ → ℝ} {u v : ℕ → ℂ}

theorem kills_zero {start : ℕ} (hr : ∀ n k, 0 ≤ R n k) (hs : Small R)
    (hu : u 0 = 1) (hv : ∀ i, ‖u i‖ ≤ V) (hc : 0 < C)
    (ht : Tested (fun i => ‖u i‖) (fun i => ‖v i‖) 0 C) (h : Kills R u v start) :
    ∀ n ≥ start, v n = 0 := by
  have hp : 0 < V := lt_of_lt_of_le (by simp [hu] : 0 < ‖u 0‖) (hv 0)
  obtain ⟨d,w,a,L,ha,hd,hw,hb,hR⟩ := hs V hp
  let N := max L start
  have snap : L ≤ N := le_max_left _ _
  have st : start ≤ N := le_max_right _ _
  have dp (i) := ha.trans_le (hd i)
  let y := fun i => ‖v i‖ / d i
  have hy (i) : 0 ≤ y i := div_nonneg (norm_nonneg _) (dp i).le
  have t : Tested (fun i => ‖u i‖) y N (C / a) := by
    intro n _ m
    apply le_trans _ (div_le_div_of_nonneg_right (ht n (Nat.zero_le _) m) ha.le)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) ha (hd _)
  have z : ∀ n ≥ N, y n = 0 := by
    apply vanishes (fun _ => norm_nonneg _) (by simp [hu]) hy hv hp hw hb (by positivity) t
    intro n hn ε he
    have lim : Tendsto (fun m => ‖∑ k ∈ Finset.range m,
        (R n (k+1) : ℂ) * u (k+1) * v (n+(k+1))‖ / d n) atTop (𝓝 (y n)) := by
      simpa only [norm_neg,y] using (h n (st.trans hn)).norm.div_const (d n)
    filter_upwards [lim.eventually_const_lt (sub_lt_self (y n) he)] with r hl
    apply sub_le_iff_le_add.mp
    refine hl.le.trans ((div_le_div_of_nonneg_right (norm_sum_le _ _) (dp n).le).trans ?_)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _ _),y]
    have hle : R n (k+1) / d n ≤ (w k + w n) / d (n+(k+1)) :=
      (div_le_div_iff₀ (dp _) (dp _)).mpr (hR n (snap.trans hn) k)
    convert mul_le_mul_of_nonneg_right hle
      (mul_nonneg (norm_nonneg (u (k+1))) (norm_nonneg (v (n+(k+1))))) using 1 <;> ring
  have tail : ∀ n ≥ N, v n = 0 := fun n hn =>
    norm_eq_zero.mp ((div_eq_zero_iff.mp (z n hn)).resolve_right (dp n).ne')
  apply Nat.decreasingInduction' (P := fun l => ∀ n ≥ l, v n = 0) _ st tail
  intro i _ low ih n hn
  rcases hn.eq_or_lt with rfl|lt
  · have e : -v i = 0 := tendsto_nhds_unique (h i low) (by
      apply tendsto_const_nhds.congr'
      filter_upwards with m
      exact (Finset.sum_eq_zero fun k _ => by rw [ih (i+(k+1)) (by omega),mul_zero]).symm)
    exact neg_eq_zero.mp e
  · exact ih _ lt


def drop (i : ℕ) : ℝ := 1 / ((i:ℝ)+1) - 1 / ((i:ℝ)+2)

theorem drop_eq (i) : drop i = 1 / (((i:ℝ)+1)*(i+2)) := by
  unfold drop
  field_simp
  ring

theorem drop_pos (i) : 0 < drop i := by rw [drop_eq]; positivity

theorem drop_sum (m r : ℕ) :
    (∑ k ∈ Finset.range r, drop (m+k)) ≤ 1/((m:ℝ)+1) := by
  have e (k : ℕ) : drop (m+k) =
      1/(((m+k:ℕ):ℝ)+1) - 1/(((m+(k+1):ℕ):ℝ)+1) := by
    simp only [drop,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun k => 1 / (((m+k:ℕ):ℝ)+1)),Nat.add_zero]
  exact sub_le_self _ (by positivity)

theorem pay (m k : ℕ) (hm : m ≤ k) (A : ℝ) (ha : 0 ≤ A) :
    A / ((k:ℝ)+1)^2 ≤ 4*A*drop (m+k) := by
  rw [drop_eq, mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have h : (m:ℝ) ≤ k := by exact_mod_cast hm
  calc
    _ ≤ A * ((2*((k:ℝ)+1)) * (2*(k+1))) := by gcongr <;> linarith
    _ = _ := by ring

/-- A summable majorant in the smaller index and arbitrarily small
fixed offsets suffice. The diagonal is chosen before the tail cut. -/
theorem small_of_decay {R : ℕ → ℕ → ℝ}
    (h : ∀ e : ℕ → ℝ, (∀ i, 0 < e i) →
      ∃ (d : ℕ → ℝ) (a A : ℝ), 0 < a ∧ 0 < A ∧ (∀ i, a ≤ d i) ∧
      (∀ k, ∀ᶠ n in atTop, R n (k+1)*d (n+(k+1)) ≤ e k * d n) ∧
      ∀ n k, R n k * d (n+k) ≤ A / (((min n k:ℕ):ℝ)+1)^2 * d n) :
    Small R := by
  intro V hv
  let b := 1/(8*V)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d,a,A,ha,hA,hd,early,late⟩ := h (fun k => b*drop k)
    (fun k => mul_pos hb (drop_pos k))
  obtain ⟨m,hm⟩ := exists_nat_gt (4*A/b)
  have cost : 4*A*(1/((m:ℝ)+1)) ≤ b := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hb).mp hm]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_all_finset (Finset.range m) (p := fun k n =>
      R n (k+1)*d (n+(k+1)) ≤ b * drop k * d n)).mpr (fun k _ => early k))
  let w := fun k => b*drop k + 4*A*drop (m+k)
  have wn (k) : 0 ≤ w k := add_nonneg (mul_nonneg hb.le (drop_pos _).le)
    (mul_nonneg (by positivity) (drop_pos _).le)
  have major (k) (hk : m ≤ k) : A/((k:ℝ)+1)^2 ≤ w k :=
    (pay m k hk A hA.le).trans (le_add_of_nonneg_left (mul_pos hb (drop_pos _)).le)
  refine ⟨d,w,a,max m N,ha,hd,wn,?_,?_⟩
  · intro r
    simp only [w, Finset.sum_add_distrib,← Finset.mul_sum]
    have h1 : (∑ k ∈ Finset.range r, drop k) ≤ 1 := by simpa using drop_sum 0 r
    have h2 := (mul_le_mul_of_nonneg_left (drop_sum m r) (by positivity : 0 ≤ 4*A)).trans cost
    apply (add_le_add (mul_le_mul_of_nonneg_left h1 hb.le) h2).trans
    unfold b
    field_simp
    norm_num
  · intro n hn k
    have dp := ha.trans_le (hd n)
    by_cases hk : k < m
    · refine (hN n (by omega) k (Finset.mem_range.mpr hk)).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 4*A)
          (drop_pos (m+k)).le)).trans (le_add_of_nonneg_right (wn n))) dp.le
    apply (late n (k+1)).trans
    apply mul_le_mul_of_nonneg_right _ dp.le
    rcases le_total n (k+1) with e|e
    · rw [min_eq_left e]
      exact (major n (by omega)).trans (le_add_of_nonneg_left (wn _))
    · rw [min_eq_right e]
      refine le_trans ?_ ((major k (by omega)).trans (le_add_of_nonneg_right (wn _)))
      gcongr
      omega


theorem small_dominated {R S : ℕ → ℕ → ℝ} (hs : Small S)
    {L : ℝ} (hl : 0 < L) (hd : ∀ n k, R n k ≤ L * S n k) : Small R := by
  intro V hv
  obtain ⟨d,w,a,N,ha,hp,hw,hb,h⟩ := hs (V*L) (mul_pos hv hl)
  refine ⟨d,fun k => L*w k,a,N,ha,hp,fun i => mul_nonneg hl.le (hw _),?_,?_⟩
  · intro m
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (hb m) hl.le).trans
    field_simp
    norm_num
  · intro n hn k
    rw [← mul_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hd n (k+1)) (ha.le.trans (hp _))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n hn k) hl.le

/-- A bounded periodic change of scale handles every partial block.
Offsets that stay inside a block strictly increase the residue.
For the others at least one late boundary weight occurs. -/
theorem block_small {R : ℕ → ℕ → ℝ} {s p : ℕ} (hp : 0 < p)
    {B : ℝ} (hb : 0 < B)
    (bound : ∀ n k, R n k ≤ B / (((min n k:ℕ):ℝ)+1)^2)
    (cross : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (s+n)/p < (s+n+k)/p → R n k ≤ ε) : Small R := by
  apply small_of_decay
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.range p) e
    ⟨0,Finset.mem_range.mpr hp⟩
  let δ := min 1 (e i / B)
  have hδ : 0 < δ := lt_min one_pos (div_pos (he i) hb)
  have h1 : δ ≤ 1 := min_le_left _ _
  let d := fun n => δ^((s+n)%p)
  have low (n) : δ^p ≤ d n := pow_le_pow_of_le_one hδ.le h1 (Nat.mod_lt _ hp).le
  have high (n) : d n ≤ 1 := pow_le_one₀ hδ.le h1
  have pos (n) : 0 < d n := lt_of_lt_of_le (by positivity) (low n)
  refine ⟨d,δ^p,B/δ^p,by positivity,by positivity,low,?_,?_⟩
  · intro k
    filter_upwards [cross (k+1) (e k * δ^p) (mul_pos (he k) (by positivity))] with n hn
    rcases (Nat.div_le_div_right (c := p) (Nat.le_add_right (s+n) (k+1))).eq_or_lt with eq|lt
    · have plus : (s+(n+(k+1)))%p = (s+n)%p + (k+1) := by
        have u := Nat.mod_add_div (s+n) p
        have v := Nat.mod_add_div (s+n+(k+1)) p
        rw [← eq] at v
        rw [← Nat.add_assoc s]
        omega
      have kd : k < p := by
        have t := Nat.mod_lt (s+(n+(k+1))) hp
        omega
      have ru : R n (k+1) ≤ B := (bound _ _).trans (div_le_self hb.le
        (one_le_pow₀ (by simp;positivity)))
      have eδ : B * δ ≤ e k := by
        rw [mul_comm]
        exact ((le_div_iff₀ hb).mp (min_le_right _ _)).trans (hi _ (Finset.mem_range.mpr kd))
      apply (mul_le_mul_of_nonneg_right ru (pos _).le).trans
      have eqd : d (n+(k+1)) = δ^(k+1)*d n := by
        simp only [d,plus,pow_add,mul_comm]
      rw [eqd,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (show δ^(k+1) ≤ δ by simpa using pow_le_pow_of_le_one hδ.le h1 (Nat.le_add_left 1 k))
        hb.le).trans eδ) (pos n).le
    · exact (mul_le_mul (hn lt) (high _) (pos _).le (by have := he k; positivity)).trans
        (by rw [mul_one];exact mul_le_mul_of_nonneg_left (low _) (he k).le)
  · intro n k
    refine (mul_le_mul (bound n k) (high _) (pos _).le (by positivity)).trans ?_
    rw [mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left (low n) (by positivity))
    field_simp
    norm_num

end Orbit
end TQ
end
