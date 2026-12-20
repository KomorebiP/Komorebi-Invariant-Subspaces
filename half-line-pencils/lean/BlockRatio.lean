module
public import Orbit
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000
namespace Orbit

open Shift
def segment (w : ℕ → ℝ) (u r : ℕ) := ∏ i ∈ Finset.range r, w (u+i)
def weight (a : ℕ → ℝ) (b : ℝ) (j : ℕ) := b*a j * Real.exp (4/((j:ℝ)+1))
def mass (w : ℕ → ℝ) (p s n : ℕ) := product w ((s+n)/p)
def kernel (w : ℕ → ℝ) (p s n k : ℕ) :=
  (mass w p s (n+k) * mass w p s 0) / (mass w p s n * mass w p s k)

structure Profile (a : ℕ → ℝ) : Prop where
  lower : ∀ i : ℕ, 1/((i:ℝ)+1) ≤ a i
  anti : Antitone a
  zero : Tendsto a atTop (𝓝 0)

variable {w a : ℕ → ℝ} {b : ℝ} {p : ℕ}

theorem seg_add (w : ℕ → ℝ) (u r) :
    product w (u+r) = product w u * segment w u r := Finset.prod_range_add _ _ _

theorem seg_succ (w : ℕ → ℝ) (u r) :
    segment w u (r+1) = segment w u r * w (u+r) := Finset.prod_range_succ _ _

theorem seg_pos (hw : ∀ i, 0 < w i) (u r) : 0 < segment w u r :=
  Finset.prod_pos fun _ _ => hw _

theorem pre_pos (hw : ∀ i, 0 < w i) (p s n) : 0 < mass w p s n := by
  unfold mass product
  exact Finset.prod_pos fun i _ => hw i

theorem kernel_pos (hw : ∀ i, 0 < w i) (p s n k) : 0 < kernel w p s n k :=
  div_pos (mul_pos (pre_pos hw _ _ _) (pre_pos hw _ _ _))
    (mul_pos (pre_pos hw _ _ _) (pre_pos hw _ _ _))

theorem Profile.pos (h : Profile a) (i) : 0 < a i :=
  lt_of_lt_of_le (by positivity) (h.lower i)

theorem Profile.wp (h : Profile a) (hb : 0 < b) (i) : 0 < weight a b i :=
  mul_pos (mul_pos hb (h.pos i)) (Real.exp_pos _)

theorem Profile.limit (h : Profile a) (b : ℝ) :
    Tendsto (weight a b) atTop (𝓝 0) := by
  have k : Tendsto (fun i : ℕ => 4/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  simpa [show weight a b = fun i => b*a i * Real.exp (4/((i:ℝ)+1)) from rfl] using (h.zero.const_mul b).mul k.rexp

theorem Profile.top (h : Profile a) (hb : 0 < b) (i) :
    weight a b i ≤ weight a b 0 := by
  have pa := h.pos 0
  have pi := h.pos i
  unfold weight
  gcongr
  · exact h.anti (Nat.zero_le _)
  · exact Nat.zero_le _

theorem Profile.base (h : Profile a) (hb : 0 < b) (i : ℕ) :
    b / ((i:ℝ)+1) ≤ weight a b i := by
  rw [← mul_one_div,weight]
  exact (mul_le_mul_of_nonneg_left (h.lower i) hb.le).trans
    (le_mul_of_one_le_right (mul_pos hb (h.pos i)).le (Real.one_le_exp_iff.mpr (by positivity)))

/-- The shifted harmonic exponential incurs at most a fixed factor. -/
theorem Profile.upper (h : Profile a) (hb : 0 < b) (u r t : ℕ) (ht : u+r ≤ t) :
    segment (weight a b) t r ≤ segment (fun i => b*a i) u r * Real.exp 4 := by
  calc
    _ ≤ ∏ i ∈ Finset.range r, b * a (u+i) * Real.exp (4/((r:ℝ)+1)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (h.wp hb _).le) (fun i _ => ?_)
      have pu := h.pos (u+i)
      have pt := h.pos (t+i)
      unfold weight
      gcongr
      · exact h.anti (by omega)
      · omega
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (seg_pos (w := fun i => b*a i)
        (fun i => mul_pos hb (h.pos i)) u r).le
      rw [Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith

theorem boost (j : ℕ) :
    ((((j:ℝ)+2)/(j+1))^4) ≤ Real.exp (4/((j:ℝ)+1)) := by
  rw [show (4:ℝ)/((j:ℝ)+1) = (4:ℕ) * (1/((j:ℝ)+1)) by push_cast; ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  convert Real.add_one_le_exp (1/((j:ℝ)+1)) using 1
  field_simp
  ring

theorem Profile.bottom (h : Profile a) (hb : 0 < b) (u r : ℕ) :
    segment (fun i => b*a i) u r * ((((u:ℝ)+r+1)/(u+1))^4) ≤
      segment (weight a b) u r := by
  induction r with
  | zero => simp [segment,div_self (show (u:ℝ)+1 ≠ 0 by positivity)]
  | succ r ih =>
    rw [seg_succ,seg_succ]
    refine le_trans ?_ (mul_le_mul ih (mul_le_mul_of_nonneg_left (boost (u+r))
      (mul_pos hb (h.pos _)).le) (by have := h.pos (u+r); positivity) (seg_pos (h.wp hb) _ _).le)
    push_cast
    apply le_of_eq
    field_simp
    ring


def steps (s p k : ℕ) := (s+k)/p - s/p

theorem step_cases (s k : ℕ) (hp : 0 < p) :
    steps s p k = k/p ∨ steps s p k = k/p + 1 := by
  unfold steps
  rw [Nat.add_div hp,Nat.add_assoc,Nat.add_sub_cancel_left]
  split <;> simp

theorem mass_add (w : ℕ → ℝ) (p s n k) :
    mass w p s (n+k) = mass w p s n * segment w ((s+n)/p) (steps (s+n) p k) := by
  unfold mass
  rw [← seg_add,steps,Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right _ _)),
    Nat.add_assoc]

theorem kernel_eq (hw : ∀ i, 0 < w i) (p s n k) :
    kernel w p s n k = segment w ((s+n)/p) (steps (s+n) p k) /
      segment w (s/p) (steps s p k) := by
  have ha := pre_pos hw p s n
  have hb := pre_pos hw p s 0
  have hc := seg_pos hw (s/p) (steps s p k)
  have e : mass w p s k = mass w p s 0 * segment w (s/p) (steps s p k) := by
    simpa using mass_add w p s 0 k
  rw [kernel,mass_add,e]
  field_simp

theorem Profile.shifted (h : Profile a) (hb : 0 < b) (hp : 0 < p)
    (s n k : ℕ) (hn : k ≤ n) :
    segment (weight a b) ((s+n)/p) (steps (s+n) p k) ≤
      segment (fun i => b*a i) (s/p) (k/p) * Real.exp 4 * max 1 (weight a b 0) := by
  have ht : s/p + k/p ≤ (s+n)/p := by
    rw [Nat.add_div hp]
    have := Nat.div_le_div_right (c := p) hn
    omega
  have bound := h.upper hb _ _ _ ht
  rcases step_cases (s+n) k hp with e|e
  · rw [e]
    exact bound.trans (le_mul_of_one_le_right ((seg_pos (h.wp hb) _ _).le.trans bound)
      (le_max_left _ _))
  · rw [e,seg_succ]
    exact mul_le_mul bound ((h.top hb _).trans (le_max_right _ _))
      (h.wp hb _).le ((seg_pos (h.wp hb) _ _).le.trans bound)

theorem Profile.initial (h : Profile a) (hb : 0 < b) (hp : 0 < p)
    (s k : ℕ) :
    segment (fun i => b*a i) (s/p) (k/p) *
        (((((s/p:ℕ):ℝ)+((k/p:ℕ):ℝ)+1)/(((s/p:ℕ):ℝ)+1))^4) *
        (min 1 b / (((s/p:ℕ):ℝ)+((k/p:ℕ):ℝ)+1)) ≤
      segment (weight a b) (s/p) (steps s p k) := by
  have bound := h.bottom hb (s/p) (k/p)
  apply (mul_le_mul_of_nonneg_right bound (by positivity)).trans
  rcases step_cases s k hp with e|e
  · rw [e]
    exact mul_le_of_le_one_right (seg_pos (h.wp hb) _ _).le
      ((div_le_one (by positivity)).mpr ((min_le_left _ _).trans (by simp;positivity)))
  · rw [e,seg_succ]
    apply mul_le_mul_of_nonneg_left _ (seg_pos (h.wp hb) _ _).le
    have t := h.base hb (s/p+k/p)
    rw [Nat.cast_add] at t
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans t

theorem compare (A B D u r k p : ℝ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hu : 0 ≤ u) (_hr : 0 ≤ r) (hk : 0 ≤ k) (hp : 0 < p) (hle : k+1 ≤ (r+1)*p) :
    A * Real.exp 4 * B ≤
      (Real.exp 4 * B * (u+1)^4 * p^3 / D / (k+1)^3) *
        (A * (((u+r+1)/(u+1))^4) * (D / (u+r+1))) := by
  have h : (k+1)^3 ≤ p^3 * (u+r+1)^3 := by
    calc
      _ ≤ ((u+r+1)*p)^3 := by gcongr;exact hle.trans (by gcongr;linarith)
      _ = p^3 * (u+r+1)^3 := by ring
  field_simp
  nlinarith

def constant (a : ℕ → ℝ) (b : ℝ) (p s : ℕ) :=
  Real.exp 4 * max 1 (weight a b 0) * (((s/p:ℕ):ℝ)+1)^4 * (p:ℝ)^3 / min 1 b

theorem Profile.decline (h : Profile a) (hb : 0 < b) (hp : 0 < p)
    (s n k : ℕ) (hn : k ≤ n) :
    kernel (weight a b) p s n k ≤ constant a b p s / ((k:ℝ)+1)^3 := by
  rw [kernel_eq (h.wp hb),div_le_iff₀ (seg_pos (h.wp hb) _ _)]
  have ha := seg_pos (w := fun i => b*a i) (fun i => mul_pos hb (h.pos i)) (s/p) (k/p)
  have ht := h.wp hb 0
  apply (h.shifted hb hp s n k hn).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.initial hb hp s k)
    (by unfold constant; positivity))
  apply compare _ _ _ _ _ _ _ ha (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
  norm_cast
  rw [add_mul,one_mul]
  exact Nat.lt_div_mul_add hp


theorem cross_bound (hw : ∀ i, 0 < w i) (hl : Tendsto w atTop (𝓝 0))
    (hp : 0 < p) (s k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (s+n)/p < (s+n+k)/p → kernel w p s n k ≤ ε := by
  have h := seg_pos hw (s/p) (steps s p k)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hl.eventually_lt_const (lt_min one_pos (mul_pos he h)))
  filter_upwards [eventually_ge_atTop (N*p)] with n hn cross
  have high : N ≤ (s+n)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  rw [kernel_eq hw,div_le_iff₀ h]
  generalize hu : (s+n)/p = u at high ⊢
  have ht : 0 < steps (s+n) p k := Nat.sub_pos_of_lt cross
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [hl,segment,Finset.prod_range_succ',Nat.add_zero]
  have prod : ∏ i ∈ Finset.range l, w (u+(i+1)) ≤ 1 := by
    calc
      _ ≤ ∏ _i ∈ Finset.range l, (1:ℝ) := Finset.prod_le_prod₀
        (fun _ _ => (hw _).le) (fun i _ => ((lt_min_iff.mp (hN _ (by omega))).1).le)
      _ = 1 := by simp
  exact (mul_le_of_le_one_left (hw u).le prod).trans (lt_min_iff.mp (hN u high)).2.le

theorem comparison {v : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (e : w =ᶠ[atTop] v) : ∃ C : ℝ, 0 < C ∧ ∀ j, product w j ≤ C * product v j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp e
  let f := fun i => product w i / product v i
  have pw (i) : 0 < product w i := Finset.prod_pos fun j _ => hw j
  have pv (i) : 0 < product v i := Finset.prod_pos fun j _ => hv j
  have same : ∀ i ≥ N, f i = f N := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih]
      simp only [f,product,Finset.prod_range_succ,hN i hi,mul_div_mul_right _ _ (hv i).ne']
  have lim : Tendsto f atTop (𝓝 (f N)) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop N] with i hi using (same i hi).symm)
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  refine ⟨C,(div_pos (pw N) (pv N)).trans_le (hC (Set.mem_range_self N)),fun j =>
    (div_le_iff₀ (pv j)).mp (hC (Set.mem_range_self j))⟩

theorem finite_change {v : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (e : w =ᶠ[atTop] v) :
    ∃ L : ℝ, 0 < L ∧ ∀ p s n k, kernel w p s n k ≤ L * kernel v p s n k := by
  obtain ⟨C,hC,c⟩ := comparison hw hv e
  obtain ⟨D,hD,d⟩ := comparison hv hw e.symm
  refine ⟨C*C*(D*D),by positivity,?_⟩
  intro p s n k
  have cu (j) : mass w p s j ≤ C * mass v p s j := c _
  have du (j) : mass v p s j ≤ D * mass w p s j := d _
  have pw := pre_pos hw p s
  have pv := pre_pos hv p s
  rw [kernel,kernel,← mul_div_assoc,div_le_div_iff₀ (mul_pos (pw _) (pw _))
    (mul_pos (pv _) (pv _))]
  apply le_trans (mul_le_mul (mul_le_mul (cu _) (cu _) (pw _).le
    (mul_pos hC (pv _)).le) (mul_le_mul (du _) (du _) (pv _).le (mul_pos hD (pw _)).le)
    (mul_pos (pv _) (pv _)).le (mul_pos (mul_pos hC (pv _)) (mul_pos hC (pv _))).le)
  exact le_of_eq (by ring)


/-- The exact cubic estimate in §3, including the finite changes. -/
theorem cubic (hp : 0 < p) (h : Profile a) (hb : 0 < b)
    (hw : ∀ i, 0 < w i) (e : w =ᶠ[atTop] weight a b) (s : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n k, kernel w p s n k ≤ B / (((min n k:ℕ):ℝ)+1)^3 := by
  obtain ⟨L,hl,le⟩ := finite_change hw (h.wp hb) e
  have ht := h.wp hb 0
  refine ⟨L * constant a b p s,by unfold constant; positivity,?_⟩
  intro n k
  rw [mul_div_assoc]
  apply (le _ _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ hl.le
  rcases le_total k n with hn|hn
  · rw [min_eq_right hn]
    exact h.decline hb hp _ _ _ hn
  · rw [min_eq_left hn,show kernel (weight a b) p s n k = kernel (weight a b) p s k n by
      unfold kernel; rw [Nat.add_comm n,mul_comm (mass _ _ _ n)]]
    exact h.decline hb hp _ _ _ hn


theorem profile_small (hp : 0 < p) (h : Profile a) (hb : 0 < b)
    (hw : ∀ i, 0 < w i) (e : w =ᶠ[atTop] weight a b) (s : ℕ) :
    Small (kernel w p s) := by
  obtain ⟨B,hB,H⟩ := cubic hp h hb hw e s
  apply block_small (s := s) hp hB _ (cross_bound hw ((h.limit b).congr' e.symm) hp s)
  intro n k
  exact (H n k).trans (div_le_div_of_nonneg_left hB.le (by positivity)
    (pow_le_pow_right₀ (by simp) (by decide)))

theorem profile_envelope {m : ℕ → ℂ} (h : Tendsto (root m) atTop (𝓝 0)) :
    Profile (envelope m) :=
  ⟨fun _ => le_max_left _ _,decreasing h,envelope_limit h⟩

end Orbit
end TQ
end
