module
public import Realization
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

namespace Gauge
open Realization

/-- Open sectors, and more generally any nonempty open cone missing zero. -/
structure Cone (V : Set ℂ) : Prop where
  nonempty : V.Nonempty
  isOpen : IsOpen V
  away : (0:ℂ) ∉ V
  scale : ∀ z ∈ V, ∀ r : ℝ, 0 < r → (r:ℂ)*z ∈ V

structure Family where
  b : ℕ → ℝ → ℝ
  pos : ∀ i t, 0 < t → 0 < b i t
  mono : ∀ i, MonotoneOn (b i) (Set.Ioi 0)

/-- It suffices to force arbitrarily large finite subsums inside individual
targets. This also avoids any need to assume the targets are disjoint. -/
def Diverges (S : Set ℂ) (b : ℝ → ℝ) :=
  ¬ Summable (fun z : S => b ‖z.val‖)

theorem divergence {S : Set ℂ} {b : ℝ → ℝ} (pos : ∀ z ∈ S, 0 ≤ b ‖z‖)
    (h : ∀ C : ℝ, ∃ (q : ℕ) (f : Fin q → ℂ) (a : ℝ), Function.Injective f ∧
      C < q*a ∧ ∀ i, f i ∈ S ∧ a ≤ b ‖f i‖) : Diverges S b := by
  classical
  intro hs
  obtain ⟨q,f,a,hf,hc,h⟩ := h (∑' z : S, b ‖z.val‖)
  let g : Fin q → S := fun i => ⟨f i,(h i).1⟩
  have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  have bd := hs.sum_le_tsum (Finset.univ.image g) (fun z _ => pos _ z.property)
  rw [Finset.sum_image hg.injOn] at bd
  apply hc.not_ge
  exact le_trans (by simp : (q:ℝ)*a ≤ ∑ _i : Fin q, a)
    ((Finset.sum_le_sum (fun i _ => (h i).2)).trans bd)

def direction (i : ℕ) : ℂ :=
  let z := TopologicalSpace.denseSeq ℂ i
  if z = 0 then 1 else z

theorem direction_ne (i : ℕ) : direction i ≠ 0 := by
  unfold direction
  dsimp
  split <;> simp_all

theorem inside {V : Set ℂ} (hv : Cone V) : ∃ i, direction i ∈ V := by
  obtain ⟨i,h⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hv.isOpen hv.nonempty
  have ne : TopologicalSpace.denseSeq ℂ i ≠ 0 := fun e => hv.away (e ▸ h)
  exact ⟨i,by simpa [direction,ne] using h⟩

def scale (j : ℕ) := (j : ℝ)+1

def rad (i j : ℕ) := ‖direction i‖ / (scale j + 1)

def target (i j : ℕ) : Set ℂ := {z | (scale j:ℂ)*z ∈ ball (direction i) (rad i j)}

def low (i j : ℕ) := ‖direction i‖ / 2 / scale j

theorem sp (j : ℕ) : 0 < scale j := by unfold scale;positivity

theorem lp (i j : ℕ) : 0 < low i j :=
  div_pos (half_pos (norm_pos_iff.mpr (direction_ne i))) (sp j)

theorem sizes (i j : ℕ) {z : ℂ} (hz : z ∈ target i j) :
    low i j ≤ ‖z‖ ∧ ‖z‖ ≤ (2*‖direction i‖)/scale j := by
  have h : ‖(scale j:ℂ)*z - direction i‖ < rad i j := by
    simpa only [target,Set.mem_ofPred_eq,mem_ball,dist_eq_norm] using hz
  have hr : rad i j ≤ ‖direction i‖ / 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₁ := norm_sub_norm_le ((scale j:ℂ)*z) (direction i)
  have h₂ := norm_sub_norm_le (direction i) ((scale j:ℂ)*z)
  rw [norm_sub_rev] at h₂
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sp _)] at h₁ h₂
  rw [low,div_le_iff₀ (sp j),le_div_iff₀ (sp j),mul_comm ‖z‖]
  constructor <;> linarith [norm_nonneg (direction i)]

theorem grows : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem contained {V : Set ℂ} (hv : Cone V) {i} (hi : direction i ∈ V) :
    ∀ᶠ j in atTop, target i j ⊆ V := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hv.isOpen.mem_nhds hi)
  have lim : Tendsto (rad i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 grows)
  filter_upwards [lim.eventually_lt_const hδ] with j hj
  intro z hz
  have sz : (scale j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sp j).ne'
  have hz' := hv.scale _ (hb (ball_subset_ball hj.le hz)) _ (inv_pos.mpr (sp j))
  rw [Complex.ofReal_inv,inv_mul_cancel_left₀ sz] at hz'
  exact hz'

def auxiliary (B : Family) : Requests where
  U l j := target (Nat.unpair l).2 j
  q l j := ⌈scale j / B.b (Nat.unpair l).1 (low (Nat.unpair l).2 j)⌉₊
  isOpen _ j := isOpen_ball.preimage (continuous_const.mul continuous_id)
  nonempty l j := by
    let i := (Nat.unpair l).2
    have hp : 0 < rad i j :=
      div_pos (norm_pos_iff.mpr (direction_ne i)) (add_pos (sp j) zero_lt_one)
    refine ⟨(scale j:ℂ)⁻¹ * direction i,?_⟩
    change (scale j:ℂ) * _ ∈ ball (direction i) (rad i j)
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (sp j).ne')]
    exact mem_ball_self hp
  away l j := fun hz => (lt_of_lt_of_le (lp _ _) (sizes _ _ hz).1).ne' norm_zero
  shrinks l ε hε := by
    have lim : Tendsto (fun j => 2*‖direction (Nat.unpair l).2‖ / scale j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grows
    filter_upwards [lim.eventually_lt_const hε] with j hj z hz using
      lt_of_le_of_lt (sizes _ _ hz).2 hj

theorem force {B : Family} {S : ℂ → Set ℂ} (h : Clusters S (auxiliary B))
    (k : ℕ) {V : Set ℂ} (hv : Cone V) {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1) :
    Diverges (V ∩ S s) (B.b k) := by
  obtain ⟨i,hi⟩ := inside hv
  obtain ⟨j,hj,hc⟩ := h (Nat.pair k i)
  have he := hc {s} isCompact_singleton (by simpa using And.intro hs hs')
  apply divergence (fun z hz => (B.pos k _ (norm_pos_iff.mpr
    (show z ≠ 0 from fun e => hv.away (e ▸ hz.1)))).le)
  intro C
  obtain ⟨n,hn,hv',hC⟩ := (he.and (hj.tendsto_atTop.eventually
    ((contained hv hi).and (grows.eventually (eventually_gt_atTop C))))).exists
  specialize hn s rfl
  dsimp only [auxiliary] at hn
  rw [Nat.unpair_pair] at hn
  obtain ⟨f,hf,hit⟩ := hn
  have hp := B.pos k _ (lp i (j n))
  exact ⟨_,f,_,hf,lt_of_lt_of_le hC ((div_le_iff₀ hp).mp (Nat.le_ceil _)),
    fun r => ⟨⟨hv' (hit r).1,(hit r).2⟩,B.mono k (lp i (j n))
      (lt_of_lt_of_le (lp i (j n)) (sizes i _ (hit r).1).1) (sizes i _ (hit r).1).1⟩⟩

def combine (r t : Requests) : Requests :=
  let a := fun l => if (Nat.unpair l).1 = 0 then r else t
  { U := fun l => (a l).U (Nat.unpair l).2
    q := fun l => (a l).q (Nat.unpair l).2
    isOpen := fun l => (a l).isOpen _
    nonempty := fun l => (a l).nonempty _
    away := fun l => (a l).away _
    shrinks := fun l => (a l).shrinks _ }

theorem separate {r t : Requests} {S : ℂ → Set ℂ} (h : Clusters S (combine r t)) :
    Clusters S r ∧ Clusters S t := by
  constructor
  · intro l
    have t' := h (Nat.pair 0 l)
    dsimp only [combine] at t'
    rw [Nat.unpair_pair] at t'
    exact t'
  · intro l
    have t' := h (Nat.pair 1 l)
    dsimp only [combine] at t'
    rw [Nat.unpair_pair] at t'
    exact t'

def powers : Family where
  b n t := (min t 1)^(n+1)
  pos n t ht := pow_pos (lt_min ht zero_lt_one) _
  mono n := by
    intro t ht u _ h
    exact pow_le_pow_left₀ (le_min (le_of_lt ht) zero_le_one) (min_le_min_right _ h) _

theorem all_powers {S : ℂ → Set ℂ} (h : Clusters S (auxiliary powers))
    {V : Set ℂ} (hv : Cone V) {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1) (p : ℝ) (hp : 0 < p) :
    Diverges (V ∩ S s) (fun t => t^p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  intro sum
  apply force h n hv hs hs'
  apply Summable.of_nonneg_of_le _ _ sum
  · intro z
    exact pow_nonneg (le_min (norm_nonneg _) zero_le_one) _
  · intro z
    change min ‖z.val‖ 1 ^ (n+1) ≤ ‖z.val‖ ^ p
    rw [← Real.rpow_natCast]
    have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr (fun e => hv.away (e ▸ z.property.1))
    refine (Real.rpow_le_rpow_of_exponent_ge (lt_min hz zero_lt_one) (min_le_right _ _)
      (show p ≤ ((n+1:ℕ):ℝ) by push_cast;linarith)).trans ?_
    exact Real.rpow_le_rpow (le_min hz.le zero_le_one) (min_le_left _ _) hp.le

theorem infinite {S : Set ℂ} {b : ℝ → ℝ} (h : Diverges S b) : S.Infinite :=
  fun hs => h (hs.summable (fun z => b ‖z‖))

structure Conclusion (S : ℂ → Set ℂ) (B : Family) : Prop where
  sectors : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ∀ V, Cone V → (V ∩ S s).Infinite
  gauges : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ∀ V, Cone V → ∀ k, Diverges (V ∩ S s) (B.b k)
  power : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ∀ V, Cone V → ∀ p : ℝ, 0 < p →
    Diverges (V ∩ S s) (fun t => t^p)

theorem consequence {S : ℂ → Set ℂ} {B : Family}
    (h : Clusters S (combine (auxiliary B) (auxiliary powers))) : Conclusion S B := by
  obtain ⟨h₁,h₂⟩ := separate h
  exact ⟨fun _ hs hn _ hv => infinite (force h₁ 0 hv hs hn),
    fun _ hs hn _ hv k => force h₁ k hv hs hn,
    fun _ hs hn _ hv => all_powers h₂ hv hs hn⟩

theorem infinitely_many {S : ℂ → Set ℂ} {B : Family} (h : Conclusion S B)
    {s : ℂ} (hs : s ≠ 0) (hn : s ≠ 1) : (S s).Infinite := by
  have hc : Cone {(0:ℂ)}ᶜ := by
    refine ⟨⟨1,one_ne_zero⟩,isClosed_singleton.isOpen_compl,fun e => e rfl,?_⟩
    exact fun z hz r hr => mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
  exact (h.sectors s hs hn _ hc).mono Set.inter_subset_right

/-- Spectra, moments, arbitrary disk requests, all open sectors, a countable
family of gauges and all positive powers for one fixed pair on ℓ∞. -/
theorem prescribe (e : Shift.Space) (g : Shift.Space →L[ℂ] ℂ) (he : e ≠ 0) (hg : g ≠ 0)
    {μ : ℂ → ℕ} (hm : Divisor.Admissible μ) (K : ℕ) (c : ℕ → ℂ) (hc : c 0 = g e)
    (req : Requests) (B : Family) :
    ∃ T : Op Shift.Space, Result T e g μ K c req ∧ Conclusion (SimpleSet T e g) B := by
  obtain ⟨T,r⟩ := Realization.prescribe e g he hg hm K c hc
    (combine req (combine (auxiliary B) (auxiliary powers)))
  obtain ⟨d,gauges⟩ := separate r.localized
  exact ⟨T,⟨r.injective,r.quasi,r.base,r.zero,r.moments,r.prescribed,r.multiplicities,
    r.eigenspaces,d⟩,consequence gauges⟩

theorem cuts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Op E} {x : E} {φ : E →L[ℂ] ℂ} {B : Family}
    (ha : spectralRadius ℂ A = 0) (h : Conclusion (SimpleSet A x φ) B)
    {s : ℂ} (hs : s ≠ 0) (hn : s ≠ 1) :
    ∃ (w : ℕ → ℂ), Function.Injective w ∧ (∀ n, w n ∈ SimpleSet A x φ s) ∧
      let M := cutSpace (fun n => φ.comp (resolvent A (w n)))
      (∀ I J, M I ≤ M J ↔ I ⊆ J) ∧
      ∀ I : Set ℕ, IsClosed (M I : Set E) ∧
        (∀ C : Op E, Commute C (A + s • φ.smulRight x) → ∀ y ∈ M I, C y ∈ M I) ∧
        (∃ u : I → M I, LinearIndependent ℂ u) ∧
        LinearIndependent ℂ (fun i : ↥(Iᶜ : Set ℕ) => (M I).mkQ (resolvent A (w i.val) x)) :=
  common_cuts ha (infinitely_many h hs hn)
end Gauge
end TQ
end
