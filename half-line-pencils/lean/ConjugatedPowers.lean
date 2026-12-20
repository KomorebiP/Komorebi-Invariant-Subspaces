module
public import ChartTests
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 300000
namespace MatchSpace
open Orbit


open Shift Separation Descent
open scoped Polynomial
variable {p n : ℕ} {l a : ℕ → ℝ} {w : Shift.Space} {x : Seq} {β M b : ℝ}
  {s t : Finset ℕ}

def Rows.linear (U : Rows) : Module.End ℂ Seq where
  toFun := U.apply
  map_add' := fun x y => by ext i; simp [Rows.apply,mul_add,Finset.sum_add_distrib]
  map_smul' := fun z x => by ext i; simp [Rows.apply,Finset.mul_sum,mul_left_comm]

def forward (l : ℕ → ℝ) (p : ℕ) : Module.End ℂ Seq where
  toFun x
    | 0 => 0
    | i+1 => (gamma l p i : ℂ) * x i
  map_add' := by intro x y;ext i;cases i <;> simp [mul_add]
  map_smul' := by intro z x;ext i;cases i <;> simp [mul_left_comm]

def model (P U : Rows) (l : ℕ → ℝ) (p : ℕ) := P.linear * forward l p * U.linear

theorem power_model (P U : Rows) (hu : U.linear * P.linear = 1) (l : ℕ → ℝ)
    (p : ℕ) (hn : 0 < n) :
    model P U l p ^ n = P.linear * forward l p ^ n * U.linear := by
  induction n,hn using Nat.le_induction with
  | base => simp [model]
  | succ i _ ih =>
    rw [pow_succ,ih,model,pow_succ]
    simp only [mul_assoc,← mul_assoc U.linear P.linear,hu,one_mul]

theorem forward_zero (l : ℕ → ℝ) (p n : ℕ) (x : Seq) (i : ℕ) (hi : i < n) :
    ((forward l p)^n) x i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    cases i with
    | zero => rfl
    | succ i =>
      change (gamma l p i : ℂ) * (((forward l p)^n) x i) = 0
      rw [ih i (by omega),mul_zero]

theorem forward_value (hl : ∀ i, 0 < l i) (p n : ℕ) (x : Seq) (i : ℕ) :
    ((forward l p)^n) x (i+n) = x i * (gain l p n i : ℂ) := by
  induction n with
  | zero => simp [gain,div_self (pre_pos hl _ _ _).ne']
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (gamma l p (i+n) : ℂ) * (((forward l p)^n) x (i+n)) = _
    have eq : gamma l p (i+n) * gain l p n i = gain l p (n+1) i := by
      have g : gamma l p (i+n) = mass l p i (n+1) / mass l p i n := by
        simp [gamma,mass,Nat.add_assoc]
      rw [g,gain,gain,div_mul_div_cancel₀ (pre_pos hl p i n).ne']
    rw [ih,mul_left_comm,← Complex.ofReal_mul,eq]

/-- An explicit upper bound for each power, using all the boundary weights. -/
def size (l : ℕ → ℝ) (p n : ℕ) := max 1 (sSup (Set.range (gain l p n)))

theorem size_pos (l : ℕ → ℝ) (p n) : 0 < size l p n := one_pos.trans_le (le_max_left _ _)

theorem size_bound (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) (i) : gain l p n i ≤ size l p n :=
  (le_csSup (gain_limit hl hd hp hn).bddAbove_range (Set.mem_range_self i)).trans
    (le_max_right _ _)

def Rows.abs (V : Rows) : Rows where
  A i j := (‖V.A i j‖ : ℂ)
  cap := V.cap
  pos := V.pos
  width := V.width
  finite i j hj := by simp [V.finite i j hj]
  rows n i := by simpa [sectionMat] using V.rows n i
  cols n j := by simpa [sectionMat] using V.cols n j

def mods (z : Inputs) : Inputs := (z.1, fun i => (‖z.2 i‖ : ℂ))

theorem mods_mem {z : Inputs} (hz : z ∈ admissible s t b M) :
    mods z ∈ admissible s t b M := by
  have h (i) : ‖(mods z).2 i‖ = ‖z.2 i‖ := by simp [mods]
  refine ⟨⟨hz.1.1,?_,?_⟩,Set.mem_iInter.mpr (fun m => ?_)⟩
  · intro i _
    simpa only [Metric.mem_closedBall,dist_zero_right,h] using
      (show ‖z.2 i‖ ≤ M from box_norm hz.1.2.1 i)
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz.1.2.2
    obtain ⟨jt,hb⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨jt,(show b ≤ ‖(mods z).2 j‖ by rw [h];exact hb)⟩⟩
  · change matching (head z.1 m) (head (mods z).2 m) ≤ M
    obtain ⟨σ,he⟩ := best (head z.1 m) (head (mods z).2 m)
    rw [he]
    simp only [head,h]
    exact (Descent.bound (head z.1 m) (head z.2 m) σ).trans (Set.mem_iInter.mp hz.2 m)


def term (U V : Rows) (l : ℕ → ℝ) (p n : ℕ) (z : Inputs) (i j : ℕ) :=
  U.apply z.1 i * (gain l p n i : ℂ) * (V.A (i+n) j * z.2 j)

theorem inner (V : Rows) (i : ℕ) (x : Seq) :
    ∑' j, V.A i j * x j = V.apply x i := by
  apply tsum_eq_sum
  intro j hj
  rw [V.finite _ j (by simpa using hj),zero_mul]

theorem abs_value (V : Rows) (i : ℕ) (z : Inputs) :
    ∑' j, ‖V.A i j * z.2 j‖ = ‖V.abs.apply (mods z).2 i‖ := by
  rw [tsum_eq_sum (s := Finset.range (V.width i)) (fun j hj => by
    rw [V.finite _ j (by simpa using hj),zero_mul,norm_zero])]
  have eq : V.abs.apply (mods z).2 i =
      ((∑ j ∈ Finset.range (V.width i), ‖V.A i j * z.2 j‖ : ℝ) : ℂ) := by
    simp [Rows.apply,Rows.abs,mods]
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg
    (fun j _ => norm_nonneg _))]

theorem absolute (U V : Rows) (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) {z : Inputs} (hz : z ∈ admissible s t b M) :
    Summable (fun q : ℕ × ℕ => ‖term U V l p n z q.1 q.2‖) := by
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro i
    apply summable_of_ne_finset_zero (s := Finset.range (V.width (i+n)))
    intro j hj
    simp [term,V.finite (i+n) j (by simpa using hj)]
  · have ht := paired_bound U V.abs (mods_mem hz)
    have hi : Function.Injective (fun k => k+n) := fun _ _ eq => Nat.add_right_cancel eq
    have sm : Summable (fun i => ‖U.apply z.1 i‖ * ‖V.abs.apply (mods z).2 (i+n)‖) :=
      summable_of_sum_range_le (fun i => by positivity) (ht _ hi)
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (sm.mul_left (size l p n))
    change ∑' j, ‖term U V l p n z i j‖ ≤ _
    simp only [term,norm_mul (U.apply z.1 i * _),tsum_mul_left,abs_value]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos hl _ _ _),
      mul_comm ‖U.apply _ _‖,mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_bound hl hd hp hn _) (by positivity)


theorem column (U V P : Rows) (hV : ∀ i j, V.A i j = P.A j i)
    (hl : ∀ i, 0 < l i) (p n : ℕ) (z : Inputs) (j : ℕ) :
    ∑' i, term U V l p n z i j =
      P.apply ((forward l p ^ n) (U.apply z.1)) j * z.2 j := by
  rw [tsum_eq_sum (s := Finset.range (P.width j)) (fun i hi => by
    have e : P.width j ≤ i := by simpa using hi
    simp [term,hV,P.finite j (i+n) (by omega)])]
  rw [P.eq _ j (n + P.width j) (by omega),Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range n)
      (f := fun k => P.A j k * (forward l p ^ n) (U.apply z.1) k)
      (fun k hk => by rw [forward_zero _ _ _ _ _ (Finset.mem_range.mp hk),mul_zero]),
    zero_add,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [term,hV,Nat.add_comm n,forward_value hl]
  ring

def bilinear (x y : Seq) := ∑' i, x i * y i



theorem exchange (f : ℕ → ℕ → ℂ) (x y : Seq)
    (hs : Summable (fun z : ℕ × ℕ => ‖f z.1 z.2‖))
    (hx : ∀ i, ∑' j, f i j = x i) (hy : ∀ j, ∑' i, f i j = y j) :
    Summable y ∧ limUnder atTop (fun m => ∑ i ∈ Finset.range m, x i) = ∑' j, y j := by
  have sm : Summable (fun z : ℕ × ℕ => f z.1 z.2) := Summable.of_norm hs
  have sm' : Summable (fun z : ℕ × ℕ => f z.2 z.1) :=
    sm.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have a : Summable (fun i => ∑' j, f i j) := sm.prod
  have d : Summable (fun j => ∑' i, f i j) := sm'.prod
  have lim := (a.congr hx).hasSum.tendsto_sum_nat
  refine ⟨d.congr hy,?_⟩
  exact lim.limUnder_eq.trans ((tsum_congr hx).symm.trans
    ((Summable.tsum_comm (f := f) sm).symm.trans (tsum_congr hy)))

theorem outer (U V : Rows) (l : ℕ → ℝ) (p n : ℕ) (z : Inputs) (i : ℕ) :
    ∑' j, term U V l p n z i j = U.apply z.1 i * (gain l p n i : ℂ) * V.apply z.2 (i+n) := by
  unfold term
  rw [tsum_mul_left,inner]

/-- Interchange of the sums is justified by an absolute bound, including
for input and row both outside the matching completion. -/
theorem response_model (U V P : Rows) (hu : U.linear * P.linear = 1)
    (hV : ∀ i j, V.A i j = P.A j i) (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) {z : Inputs} (hz : z ∈ admissible s t b M) :
    Summable (fun j => (model P U l p ^ n) z.1 j * z.2 j) ∧
    response l p n (U.apply z.1) (V.apply z.2) = bilinear ((model P U l p ^ n) z.1) z.2 := by
  apply exchange (term U V l p n z)
    (fun i => U.apply z.1 i * (gain l p n i : ℂ) * V.apply z.2 (i+n))
    (fun j => (model P U l p ^ n) z.1 j * z.2 j)
    (absolute U V hl hd hp hn hz) (outer U V l p n z)
  intro j
  rw [column U V P hV hl,power_model P U hu l p (hp.trans_le hn)]
  rfl

end MatchSpace
end TQ
end
