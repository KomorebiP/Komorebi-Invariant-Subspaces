module
public import KrylovCoupling
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

open MatchSpace Separation Shift Orbit
variable {Ω : ℂ → ℂ} {F : Frame} {f : ℂ → ℂ} {a d start : ℕ} {p : Two}
  {w : ℕ → ℝ} {η ρ β κ : ℝ}

/-- Pull a block row back through the orbit basis, without a change
of the physical model on the half-line. -/
def layer (F : Frame) (d : ℕ) (g : ℕ → Functional) (j : ℕ) : Functional :=
  ∑ i ∈ Finset.range d, g j (F.x i) • atRow (j*d+i)

theorem layers_sum {g : ℕ → Functional} (sg : Summable fun j => ‖g j‖)
    (F : Frame) (d : ℕ) : Summable (layer F d g) := by
  refine Summable.of_norm_bounded (sg.mul_right (∑ i ∈ Finset.range d, ‖F.x i‖)) ?_
  intro j
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (atRow_norm _)).trans ((g j).le_opNorm _)

theorem layers_apply {g : ℕ → Functional} (sg : Summable fun j => ‖g j‖)
    (F : Frame) (j i : ℕ) (hi : i < d) :
    (∑' k, layer F d g k) (columnVec ident (j*d+i)) = g j (F.x i) := by
  let x := columnVec ident (j*d+i)
  have e := (ContinuousLinearMap.apply ℂ ℂ x).hasSum (layers_sum sg F d).hasSum
  change HasSum (fun k => layer F d g k x) _ at e
  suffices h : HasSum (fun k => layer F d g k x) (g j (F.x i)) from e.unique h
  convert hasSum_ite_eq j (g j (F.x i)) using 1
  funext k
  have val (r : ℕ) : atRow (k*d+r) x = if k*d+r = j*d+i then 1 else 0 := rfl
  simp only [layer,sum_apply,smul_apply,smul_eq_mul,val]
  by_cases h : k = j
  · subst k
    simp [mul_ite,hi]
  · have aux (r) (hr : r ∈ Finset.range d) : k*d+r ≠ j*d+i := by
      rw [Finset.mem_range] at hr
      rcases lt_or_gt_of_ne h with h'|h'
      · have hle := Nat.mul_le_mul_right d (show k+1 ≤ j from h')
        rw [Nat.succ_mul] at hle
        omega
      · have hle := Nat.mul_le_mul_right d (show j+1 ≤ k from h')
        rw [Nat.succ_mul] at hle
        omega
    rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro r hr
    rw [ite_eq_right (aux r hr),mul_zero]

theorem repeat_product (w : ℕ → ℝ) (ε : ℝ) (d j i : ℕ) (hi : i < d) :
    mass (fun k => ε*w k) d 0 (j*d+i) = ε^j * product w j := by
  have h : (j*d+i)/d = j := by
    rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]
  simp [mass,h,product,Finset.prod_mul_distrib]

theorem all_cuts (d : ℕ) (hd : 0 < d) (l : ℕ → ℝ) (hl : ∀ i, 0 < l i) (n : ℕ) :
    ∃ c : Cut, c.m = d*(n+1) ∧ c.massAt = mass l d 0 ∧ c.P = ident ∧ c.U = ident := by
  have e : ident.linear * ident.linear = 1 := by rw [ident_linear,one_mul]
  refine ⟨⟨d*(n+1),by positivity,ident,ident,e,e,?_,?_,?_,mass l d 0,
    pre_pos hl d 0⟩,rfl,rfl,rfl,rfl⟩
  all_goals intro i hi k hk; exact ite_eq_right (by omega)

theorem Interpolation.limit (I : Interpolation F f p a d η ρ β κ w start) :
    Tendsto (fun i => amp η ρ d * I.u i) atTop (𝓝 0) := by
  obtain ⟨m,hm,he⟩ := I.late
  have ht : Tendsto (fun i => β * weights m i) atTop (𝓝 0) := by
    simpa using (weights_limit hm).const_mul β
  have e : I.u =ᶠ[atTop] fun i => β * weights m i := he
  simpa using (ht.congr' e.symm).const_mul (amp η ρ d)

def Interpolation.next {u : ℂ[X]} (I : Interpolation F (negDet Ω u) p a d η ρ β κ w start)
    (hp : graded a p) (hd : a < d) (hη : 0 < η) (hρ : 0 < ρ) : Old Ω where
  u := update u p a d η ρ
  p := d
  hp := by omega
  l := fun i => amp η ρ d * I.u i
  pos i := mul_pos (by unfold amp; positivity) (I.pos i).1
  zero := I.limit
  P := ident
  U := ident
  ψ := ∑' j, layer F d I.g j
  coeff n := by
    have hd₀ : 0 < d := by omega
    obtain ⟨j,i,hi,rfl⟩ : ∃ j i, i < d ∧ n = j*d+i :=
      ⟨n/d,n%d,Nat.mod_lt _ hd₀,by rw [Nat.mul_comm,Nat.div_add_mod]⟩
    rw [map_smul,smul_eq_mul,layers_apply I.finite F j i hi,repeat_product _ _ _ _ _ hi,
      Complex.ofReal_mul,Complex.ofReal_pow,update_det Ω u hp hd]
    exact I.moment j i hi
  cuts := Eventually.of_forall (all_cuts d (by omega) _
    fun i => mul_pos (by unfold amp;positivity) (I.pos i).1)

/-- Finite choices allowed to depend on the stage and its old model. -/
structure Settings where
  H : ℕ
  height : 0 < H
  σ : ℕ → ℂ
  J : ℕ
  enough : H ≤ J
  β : ℝ
  scale : 0 < β
  w : ℕ → ℝ
  pos : ∀ i, 0 < w i
  flat : ∀ᶠ i in atTop, w i = β
  ξ : ℝ
  tol : 0 < ξ
  κ : ℝ
  cost : 0 < κ
  minCut : ℕ
  start : ℕ
  ceiling : Cut → ℝ
  small : ∀ c, 0 < ceiling c

namespace Settings
variable (s : Settings)

def Z := Krylov.coupling s.H s.β s.σ
def q := kernelPoly s.Z s.H
def deg := maxOrder s.Z s.H
theorem order : graded s.deg s.q := order_kernel (bounded_order _ _)

structure Link (o next : Old Ω) where
  c : Cut
  long : s.minCut ≤ c.m
  mult : ∃ n, c.m = o.p*(n+1)
  oldP : c.P = o.P
  oldU : c.U = o.U
  masses : c.massAt = mass o.l o.p 0
  ρ : ℝ
  hρ : 0 < ρ
  small : ρ < s.ξ
  η : ℝ
  hη : 0 < η
  cap : η < s.ceiling c
  tight : η*s.β < 1
  d : ℕ
  result : Result Ω o s.q s.deg s.J s.w s.β s.κ s.ξ c ρ hρ η d s.start
  same : next = result.data.next (xi_graded s.order s.J) result.degree hη hρ
end Settings

/-- This extension is in orbit coordinates. Each transition uses the
actual adjusted weights and row of the preceding interpolation.
The comparison of consecutive realizations in a common physical
coordinate system is a separate question. -/
def stages (hΩ : Differentiable ℂ Ω) (plan : ℕ → Old Ω → Settings) :
    Schedule.Extension (Old Ω) where
  p o := o.u
  live _ o := o.P = ident ∧ o.U = ident
  link n o next := Nonempty ((plan n o).Link o next)
  extend := by
    intro n o _ R hR
    let s := plan n o
    have ht := Krylov.at_zero s.H s.β s.σ
    obtain ⟨hz,hne,hj,ρ,hρ,_,hξ,hr,late⟩ := interpolate_step hΩ o s.order
      (constant_zero _ _) ((kernel_length _ _).trans s.enough)
      s.scale s.pos s.flat (kernel_slice ht s.height) s.cost s.tol R hR
    obtain ⟨k,hk,c,hm,hP,hU,he,aux⟩ := ((eventually_ge_atTop s.minCut).and late).exists
    obtain ⟨η,hη,hη₀,hq,last⟩ := aux (s.ceiling c) (s.small c)
    refine ⟨η,ρ,(xi s.q s.J).coeff,(xi s.q s.J).natDegree,by exact_mod_cast hη.ne',
      by exact_mod_cast hρ.ne',by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ],
      hz,hne,hj,?_⟩
    filter_upwards [last] with d hd
    obtain ⟨r⟩ := hd s.start
    have hl : s.minCut ≤ c.m := by
      rw [hm]
      exact (hk.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ o.hp)
    exact ⟨r.data.next (xi_graded s.order s.J) r.degree hη hρ,⟨rfl,rfl⟩,
      ⟨⟨c,hl,⟨k,hm⟩,hP,hU,he,ρ,hρ,hξ,η,hη,hη₀,hq,d,r,rfl⟩⟩,r.polynomial⟩

open Placement

/-- All stages have the prescribed moments and the extra nonzero
moment. The same run supplies the charts for every request. -/
theorem scheduled {K : ℕ} (hΩ : Differentiable ℂ Ω) (h0 : Ω 0 = 1)
    (plan : ℕ → Old Ω → Settings) (req : Requests) (b : ℕ → ℂ) :
    ∃ r : Schedule.Run (stages hΩ plan) Ω req (K+3),
      (r.a 0).state.u = Jet.seed Ω b K ∧
      (∀ n, Nonempty ((plan n (r.a n).state).Link (r.a n).state (r.a (n+1)).state)) ∧
      (∀ l, StageSupply r.u r.R Ω (req.U l) (req.q l)) ∧
      ∀ n, let o := (r.a n).state
           let m := fun i => o.ψ ((mass o.l o.p 0 i:ℂ) • columnVec o.P i)
           (∀ z : ℂ, HasSum (fun i => z^(i+1)*m i) (1-Ω z * Complex.exp (r.u n z))) ∧
             (∀ i ≤ K, m i = b i) ∧ m (K+1) = 1 := by
  obtain ⟨o,hu,hP,hU,_⟩ := old_seed hΩ (Jet.seed Ω b K)
  have mark : ((stages hΩ plan).p o).coeff (K+3) ≠ 0 := by
    change o.u.coeff _ ≠ 0
    rw [hu,seed_mark]
    exact one_ne_zero
  obtain ⟨r,eq⟩ := Schedule.construct (stages hΩ plan) hΩ h0 (by omega : 0 < K+3)
    req o ⟨hP,hU⟩ mark
  refine ⟨r,by rw [eq,hu],fun n => (r.follows n).link,r.supply,?_⟩
  intro n
  let a := (r.a n).state
  have hjet (i) (hi : i ≤ K+3) : a.u.coeff i = (Jet.seed Ω b K).coeff i := by
    have h := r.jet n i hi
    rw [eq] at h
    exact h.trans (congrArg (fun p : ℂ[X] => p.coeff i) hu)
  have az : a.u.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,hjet 0 (by omega),coeff_zero_eq_eval_zero,seed_zero h0]
  have hs (z : ℂ) :
      HasSum (fun i => z^(i+1) * a.ψ ((mass a.l a.p 0 i:ℂ) • columnVec a.P i))
        (1-Ω z * Complex.exp (a.u.eval z)) := by
    simp_rw [a.coeff]
    convert full_series (negDet_entire hΩ a.u) z using 1
    rw [negDet,negDet,h0,az,Complex.exp_zero]
    ring
  exact ⟨hs,Jet.moments hΩ h0 hjet _ hs⟩

end Bands
end TQ
end
