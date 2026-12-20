module
public import Placement
@[expose] public section
open Filter ContinuousLinearMap Metric
open scoped Topology ENNReal Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 1800000

open Placement
/-- A countable collection of shrinking open targets. A zero request
for the number of points is allowed. The paper takes positive counts. -/
structure Requests where
  U : ℕ → ℕ → Set ℂ
  q : ℕ → ℕ → ℕ
  isOpen : ∀ l j, IsOpen (U l j)
  nonempty : ∀ l j, (U l j).Nonempty
  away : ∀ l j, (0:ℂ) ∉ U l j
  shrinks : ∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w ∈ U l j, ‖w‖ < ε

namespace Schedule

/-- One-step extension property. The relation can retain the operator
estimates, cuts and margins. It does not prescribe a chart, visits to
any targets, or a sequence of models. -/
structure Extension (σ : Type*) where
  p : σ → ℂ[X]
  live : ℕ → σ → Prop
  link : ℕ → σ → σ → Prop
  extend : ∀ n a, live n a → ∀ R : ℝ, 0 < R →
    ∃ (η ρ : ℂ) (B : ℕ → ℂ[X]) (J : ℕ),
      η ≠ 0 ∧ ρ ≠ 0 ∧ ‖ρ‖ * R < 1 ∧ B 0 = 0 ∧ B J ≠ 0 ∧ 0 < J ∧
      ∀ᶠ d in atTop, ∃ a', live (n+1) a' ∧ link n a a' ∧
        ∀ z : ℂ, (p a').eval z = (p a).eval z + bump (polys B) J η ρ d z

variable {σ : Type*} {Ω : ℂ → ℂ} {N : ℕ}

theorem radius (p : ℂ[X]) (hp : 0 < p.natDegree) (n : ℕ) (K : ℝ) :
    ∃ R : ℝ, K < R ∧ (n:ℝ)+1 < R ∧
      ∀ z : ℂ, ‖z‖ = R → (n:ℝ)+2 ≤ ‖p.eval z‖ := by
  have grow : Tendsto (fun z : ℂ => ‖p.eval z‖)
      (comap (fun z : ℂ => ‖z‖) atTop) atTop :=
    p.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hp) tendsto_comap
  obtain ⟨R,h₁,h₂,h₃⟩ :=
    ((eventually_gt_atTop K).and ((eventually_gt_atTop ((n:ℝ)+1)).and
      (eventually_comap.mp (grow.eventually_ge_atTop ((n:ℝ)+2))))).exists
  exact ⟨R,h₁,h₂,h₃⟩

structure Node (e : Extension σ) (N n : ℕ) where
  state : σ
  ok : e.live n state
  mark : (e.p state).coeff N ≠ 0
  R : ℝ
  grows : (n:ℝ)+1 < R
  circle : ∀ z : ℂ, ‖z‖ = R → (n:ℝ)+2 ≤ ‖(e.p state).eval z‖

variable {e : Extension σ} {n : ℕ} {req : Requests}

def visit (n : ℕ) := n.unpair.1

structure Follows (Ω : ℂ → ℂ) (req : Requests) (a : Node e N n) (b : Node e N (n+1)) : Prop where
  link : e.link n a.state b.state
  larger : a.R < b.R
  jet : ∀ k ≤ N, (e.p b.state).coeff k = (e.p a.state).coeff k
  small : ∀ z : ℂ, ‖z‖ ≤ a.R → ‖(e.p b.state).eval z - (e.p a.state).eval z‖ ≤ (1/2:ℝ)^(n+1)
  supply : ∃ j > n, ∃ c : Patch Ω (fun z => (e.p b.state).eval z) (req.U (visit n) j),
    (∀ t ∈ disk, ‖c.z t‖ ≤ b.R) ∧
    (n:ℝ) + (req.q (visit n) j : ℝ)*‖period‖ ≤ ‖(c.m:ℂ)*period‖/8

theorem successor (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1) (hN : 0 < N)
    (req : Requests) (a : Node e N n) :
    ∃ b : Node e N (n+1), Follows Ω req a b := by
  have hr : 0 < a.R := by linarith [a.grows, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨η,ρ,B,J,hη,hρ,hρ',hz,hb,hj,ext⟩ := e.extend n a.state a.ok a.R hr
  obtain ⟨j,hjn,hju⟩ :=
    ((eventually_gt_atTop n).and (req.shrinks (visit n) _ (norm_pos_iff.mpr hρ))).exists
  let M := 8 * ((n:ℝ) + (req.q (visit n) j : ℝ)*‖period‖)
  have sel := step (N+1) hr hρ' B hz hb hj hη hΩ h0 (e.p a.state)
    (req.isOpen (visit n) j) (req.nonempty _ _)
    (fun w hw => ⟨fun h => req.away _ _ (h ▸ hw),hju w hw⟩)
    M ((1/2:ℝ)^(n+1)) (by positivity)
  obtain ⟨d,⟨s,hs,hlink,he⟩,r,eq,bd,c,hc⟩ := (ext.and sel).exists
  have pol : e.p s = e.p a.state + Polynomial.X^(N+1)*r := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_add,he,eq]
  have jet (k : ℕ) (hk : k ≤ N) : (e.p s).coeff k = (e.p a.state).coeff k := by
    rw [pol,Polynomial.coeff_add,Polynomial.coeff_X_pow_mul',ite_eq_right (by omega),add_zero]
  have mark : (e.p s).coeff N ≠ 0 := by rw [jet _ le_rfl]; exact a.mark
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    c.chart.continuousOn
  obtain ⟨R,hR,growth,low⟩ := radius (e.p s)
    (hN.trans_le (Polynomial.le_natDegree_of_ne_zero mark)) (n+1) (max C a.R)
  refine ⟨⟨s,hs,mark,R,growth,low⟩,hlink,lt_of_le_of_lt (le_max_right _ _) hR,jet,?_,?_⟩
  · intro z h
    change ‖(e.p s).eval z - (e.p a.state).eval z‖ ≤ _
    rw [pol,Polynomial.eval_add,add_sub_cancel_left]
    exact bd z h
  · refine ⟨j,hjn,?_⟩
    change ∃ p : Patch Ω (fun z => (e.p s).eval z) _, _
    rw [pol]
    refine ⟨c,fun t ht => (hC t ht).trans ((le_max_left _ _).trans hR.le),?_⟩
    dsimp [M] at hc
    linarith

/-- A schedule records the actual chosen states, retaining every link in
the original one-step relation. -/
structure Run (e : Extension σ) (Ω : ℂ → ℂ) (req : Requests) (N : ℕ) where
  a : ∀ n, Node e N n
  follows : ∀ n, Follows Ω req (a n) (a (n+1))

theorem construct (e : Extension σ) (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (hN : 0 < N) (req : Requests) (s : σ) (hs : e.live 0 s) (hm : (e.p s).coeff N ≠ 0) :
    ∃ r : Run e Ω req N, (r.a 0).state = s := by
  obtain ⟨R,_,hr,hc⟩ := radius (e.p s)
    (hN.trans_le (Polynomial.le_natDegree_of_ne_zero hm)) 0 0
  have suc : ∀ n (a : Node e N n), ∃ b : Node e N (n+1), Follows Ω req a b :=
    fun _ => successor hΩ h0 hN req
  choose f hf using suc
  let a := Nat.rec (motive := fun n => Node e N n) ⟨s,hs,hm,R,hr,hc⟩ f
  exact ⟨⟨a,fun n => hf n (a n)⟩,rfl⟩

namespace Run
variable (r : Run e Ω req N)

def u (n : ℕ) (z : ℂ) := (e.p (r.a n).state).eval z
def R (n : ℕ) := (r.a n).R

theorem jet (n k : ℕ) (hk : k ≤ N) :
    (e.p (r.a n).state).coeff k = (e.p (r.a 0).state).coeff k := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((r.follows n).jet k hk).trans ih

theorem ordered : Monotone r.R :=
  (strictMono_nat_of_lt_succ (f := r.R) (fun n => (r.follows n).larger)).monotone

theorem supply (l : ℕ) : StageSupply r.u r.R Ω (req.U l) (req.q l) := by
  intro threshold n
  let i := Nat.pair l (max threshold n)
  have hi : max threshold n ≤ i := Nat.right_le_pair _ _
  have vi : visit i = l := by simp [visit,i]
  have h := (r.follows i).supply
  rw [vi] at h
  obtain ⟨j,hj,c,loc,hc⟩ := h
  have hn : (n:ℝ) ≤ i := by exact_mod_cast (le_max_right _ _).trans hi
  refine ⟨j,lt_of_le_of_lt ((le_max_left _ _).trans hi) hj,
    ⟨i+1,c.m,c.z,c.H,c.large,?_,?_,?_,?_,c.analytic,c.chart,c.inj⟩,
    (add_le_add hn le_rfl).trans hc⟩
  · exact fun t ht => c.initial t (by simpa [disk] using ht)
  · exact fun t ht => loc t (by simpa [disk] using ht)
  · exact fun t ht => c.inside t (by simpa [disk] using ht)
  · exact fun t ht => c.logdet t (by simpa [disk] using ht)
end Run

/-- The analytic part alone has an unconditional extension, with a single
monomial. This does not assert realization by operator matrices. -/
def scalar : Extension ℂ[X] where
  p := id
  live := fun _ _ => True
  link := fun _ _ _ => True
  extend := by
    intro n a _ R hR
    let ρ := ((2*R)⁻¹:ℝ)
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    let B : ℕ → ℂ[X] := fun j => if j = 1 then 1 else 0
    refine ⟨1,(ρ:ℂ),B,1,one_ne_zero,by exact_mod_cast hρ.ne',?_,by simp [B],
      by simp [B],Nat.one_pos,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
      dsimp only [ρ]
      field_simp
      linarith
    · refine Eventually.of_forall fun d =>
        ⟨a + Polynomial.C ((ρ:ℂ)^d) * Polynomial.X^d,trivial,trivial,?_⟩
      intro z
      simp [bump,polys,B,v,mul_pow]

/-- With no operator hypotheses there is a sequence of normalized polynomial
exponents agreeing with the seed through N, meeting every chart request. -/
theorem polynomial_schedule (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (req : Requests) (s : ℂ[X]) (hs : s.eval 0 = 0) (hN : 0 < N) (hm : s.coeff N ≠ 0) :
    ∃ (p : ℕ → ℂ[X]) (R : ℕ → ℝ),
      p 0 = s ∧ (∀ n k, k ≤ N → (p n).coeff k = s.coeff k) ∧
      (∀ n, (p n).eval 0 = 0) ∧ Monotone R ∧
      (∀ n : ℕ, (n:ℝ)+1 < R n) ∧
      (∀ n z, ‖z‖ = R n → (n:ℝ)+2 ≤ ‖(p n).eval z‖) ∧
      (∀ n z, ‖z‖ ≤ R n → ‖(p (n+1)).eval z - (p n).eval z‖ ≤ (1/2:ℝ)^(n+1)) ∧
      (∀ l, StageSupply (fun n z => (p n).eval z) R Ω (req.U l) (req.q l)) := by
  obtain ⟨r,hr⟩ := construct scalar hΩ h0 hN req s trivial hm
  refine ⟨fun n => (r.a n).state, r.R, hr, ?_, ?_, r.ordered,
    fun n => (r.a n).grows,fun n => (r.a n).circle,
    fun n => (r.follows n).small,r.supply⟩
  · intro n k hk
    rw [← hr]
    exact r.jet n k hk
  · intro n
    rw [← Polynomial.coeff_zero_eq_eval_zero,← hs,← Polynomial.coeff_zero_eq_eval_zero,← hr]
    exact r.jet n 0 (Nat.zero_le _)

/-- Norm comparisons at successive cuts. No Cauchy, limiting spectral
radius, root location or stage-supply hypotheses occur here. The model
norm can be the maximum of the two endpoint norms. -/
structure Cuts {e : Extension σ} (r : Run e Ω req N)
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : E) where
  A : ℕ → Op F
  B : ℕ → Op E
  f : ℕ → E →L[ℂ] ℂ
  m : ℕ → ℕ → ℂ
  C : ℝ
  pos : 0 ≤ C
  cutStep : ∀ n, ‖B (n+1) - B n‖ ≤ C * (1/2:ℝ)^n
  rowStep : ∀ n, ‖f (n+1) - f n‖ ≤ C * (1/2:ℝ)^n
  modelStep : ∀ n, ‖A (n+1)‖ ≤ ‖A n‖ + C * (1/2:ℝ)^n
  momentBound : ∀ n k, ‖m n k‖ ≤ C * ‖A n ^ k‖
  series : ∀ n z, HasSum (fun k => z^(k+1)*m n k) (1-Ω z*Complex.exp (r.u n z))
  matching : ∀ k, ∀ᶠ n in atTop, m n k = f n ((B n ^ k) x)
  compression : ∀ n k, 0 < k → ‖B n ^ k‖ ≤ ‖A n ^ k‖
  powerStep : ∀ i : ℕ, ∃ k : ℕ, 0 < k ∧
    ‖A i ^ k‖ ≤ ((1/2:ℝ)^i)^k / 2 ∧
    ∀ n ≥ i, ‖A (n+1) ^ k‖ ≤ ‖A n ^ k‖ + (1/2:ℝ)^(n-i+2) * ((1/2:ℝ)^i)^k

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {r : Run e Ω req N}

namespace Cuts
variable (d : Cuts r E F x)

theorem bound (n : ℕ) : ‖d.A n‖ + 2*d.C*(1/2:ℝ)^n ≤ ‖d.A 0‖ + 2*d.C := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ]
    linarith [d.modelStep n]

theorem sparse (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ j in atTop,
      ‖d.B j ^ k‖ ≤ ε ^ k ∧ ‖d.A j ^ k‖ ≤ ε ^ k := by
  obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually_lt_const he).exists
  obtain ⟨k,hk,base,step⟩ := d.powerStep i
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  suffices h : ‖d.A j ^ k‖ ≤ ε^k from ⟨(d.compression _ _ hk).trans h,h⟩
  let v := ((1/2:ℝ)^i)^k
  have aux : ‖d.A j ^ k‖ + (1/2:ℝ)^(j-i+1) * v ≤ v := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [Nat.sub_self,zero_add,pow_one]
      dsimp only [v]
      linarith
    | succ j hj ih =>
      have h := step j hj
      rw [show j+1-i+1=j-i+1+1 by omega,pow_succ]
      rw [show j-i+2=j-i+1+1 by omega,pow_succ (1/2:ℝ) (j-i+1)] at h
      dsimp only [v] at ih ⊢
      linarith
  exact (le_trans (le_add_of_nonneg_right (by dsimp [v]; positivity)) aux).trans
    (pow_le_pow_left₀ (by positivity) hi.le k)

/-- Build all stage hypotheses from one-step bounds and the schedule. -/
def stages (zero : (e.p (r.a 0).state).eval 0 = 0) : Stages E F x Ω where
  B := d.B
  f := d.f
  cuts := cauchySeq_of_le_geometric (1/2) d.C (by norm_num) (fun n => by
    rw [dist_comm,dist_eq_norm]; exact d.cutStep n)
  rows := cauchySeq_of_le_geometric (1/2) d.C (by norm_num) (fun n => by
    rw [dist_comm,dist_eq_norm]; exact d.rowStep n)
  A := d.A
  m := d.m
  u := r.u
  moment := d.matching
  series := d.series
  bounded := by
    have pos := d.pos
    refine ⟨‖d.A 0‖+2*d.C,by positivity,fun n =>
      (le_add_of_nonneg_right (by positivity)).trans (d.bound n),?_⟩
    exact fun n k => (d.momentBound n k).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (d.A 0)]) (norm_nonneg _))
  sparse := d.sparse
  entire := fun _ => Polynomial.differentiable _
  normalized := by
    intro n
    unfold Run.u
    rw [← Polynomial.coeff_zero_eq_eval_zero,r.jet n 0 (Nat.zero_le _),
      Polynomial.coeff_zero_eq_eval_zero,zero]
  R := r.R
  ordered := r.ordered
  grows := fun n => (r.a n).grows
  circle := fun n => (r.a n).circle
  step := fun n => (r.follows n).small
end Cuts

theorem Cuts.scheduled [CompleteSpace E] [Nontrivial E] [Nontrivial F]
    (d : Cuts r E F x) (zero : (e.p (r.a 0).state).eval 0 = 0)
    (hΩ : Differentiable ℂ Ω)
    (sep : ∀ (y : E) (ψ : E →L[ℂ] ℂ), y ≠ 0 → ψ ≠ 0 → Nonempty (CutTest d.B y ψ))
    (K : ℕ) (c : ℕ → ℂ) (fix : ∀ k ≤ K, ∀ᶠ n in atTop, d.m n k = c k)
    (extra : ∀ᶠ n in atTop, d.m n (K+1) = 1) :
    ∃ (T : Op E) (φ : E →L[ℂ] ℂ),
      Tendsto d.B atTop (𝓝 T) ∧ Tendsto d.f atTop (𝓝 φ) ∧
      x ≠ 0 ∧ φ ≠ 0 ∧ (∀ k ≤ K, φ ((T^k) x) = c k) ∧
      NoInvariant T ∧ (∀ y : E, y ≠ 0 → ∀ k : ℕ, DenseRange (orbitMap T ((T^k) y))) ∧
      spectrum ℂ T = {0} ∧
      spectrum ℂ (T + φ.smulRight x) = insert 0 {w : ℂ | w ≠ 0 ∧ Ω w⁻¹ = 0} ∧
      (∀ (w : ℂ), w ≠ 0 → ∀ n : ℕ, analyticOrderAt Ω w⁻¹ = ↑(n+1:ℕ) →
        Multiplicity (T + φ.smulRight x) w (n+1)) ∧
      ∀ l, Supply T x φ (req.U l) (req.q l) := by
  obtain ⟨T,φ,hB,hf,hx,hφ,hc,hn,hd,h0,h1,hm,hs⟩ :=
    stage_prescription (d.stages zero) hΩ sep K c fix extra
  exact ⟨T,φ,hB,hf,hx,hφ,hc,hn,hd,h0,h1,hm,fun l => hs _ _ (r.supply l)⟩

end Schedule
end TQ
end
