module
public import ProvisionalRows
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ
set_option maxHeartbeats 600000
namespace Bands
open Jet

/-- Outer variable v, inner variable s. -/
abbrev Two := Polynomial ℂ[X]
def graded (a : ℕ) (p : Two) := ∀ i, (p.coeff i).natDegree ≤ i*a
def ev (s v : ℂ) : Two →+* ℂ := eval₂RingHom (evalRingHom s) v
def fibre (p : Two) (s v : ℂ) := ev s v p
variable {p q : Two} {a d : ℕ}

theorem fibre_map (p : Two) (s : ℂ) :
    fibre p s = fun v => (p.map (evalRingHom s)).eval v := by
  funext v
  exact eval₂_eq_eval_map _

theorem entire (p : Two) (s : ℂ) : Differentiable ℂ (fibre p s) := by
  rw [fibre_map]
  exact Polynomial.differentiable _

theorem jet (p : Two) (s : ℂ) (i : ℕ) :
    coeffAt (fibre p s) i = (p.coeff i).eval s := by
  rw [fibre_map,poly_coeff,coeff_map]
  rfl

theorem origin (p : Two) (s : ℂ) : fibre p s 0 = (p.coeff 0).eval s := by
  simpa [coeffAt] using jet p s 0

theorem graded.mul (hp : graded a p) (hq : graded a q) : graded a (p*q) := by
  intro n
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro x hx
  have e := Finset.mem_antidiagonal.mp hx
  exact natDegree_mul_le.trans ((Nat.add_le_add (hp _) (hq _)).trans
    (by rw [← Nat.add_mul,e]))

theorem graded.scalar (a : ℕ) (x : ℂ) : graded a (C (C x)) := by
  intro i
  simp only [coeff_C]
  split <;> simp

theorem graded.pow (hp : graded a p) (k : ℕ) : graded a (p^k) := by
  induction k with
  | zero => simpa using scalar a 1
  | succ k ih => rw [pow_succ]; exact ih.mul hp

def approx (φ : ℂ → ℂ) (N : ℕ) (p : Two) : Two :=
  ∑ i ∈ Finset.range N, C (C (coeffAt φ i)) * p^i

theorem graded.approx (hp : graded a p) (φ : ℂ → ℂ) (N : ℕ) :
    graded a (Bands.approx φ N p) := by
  intro j
  rw [Bands.approx,finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => ((scalar a _).mul (hp.pow i)) j

theorem eval_approx (φ : ℂ → ℂ) (N : ℕ) (p : Two) (s v : ℂ) :
    fibre (approx φ N p) s v = (Jet.trunc N (coeffAt φ)).eval (fibre p s v) := by
  have ce (z : ℂ) : ev s v (C (C z)) = z := by
    change eval₂ (evalRingHom s) v (C (C z)) = z
    rw [eval₂_C]
    exact eval_C
  simp [fibre,approx,Jet.trunc,eval_finsetSum,ce]

theorem trunc_germ {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (N : ℕ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      φ z - (Jet.trunc N (coeffAt φ)).eval z = z^N * r z := by
  apply (vanish hφ ((Polynomial.differentiable _).analyticAt _)).mp
  intro i hi
  rw [poly_coeff,coeff_trunc,ite_eq_left hi]

theorem compose_trunc {φ g : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (N : ℕ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      φ (g z) - (Jet.trunc N (coeffAt φ)).eval (g z) = z^N * r z := by
  obtain ⟨r,hr,eq⟩ := trunc_germ hφ N
  obtain ⟨b,hb,he⟩ := (vanish (n := 1) hg (analyticAt_const (v := (0:ℂ)))).mp
    (fun i hi => by obtain rfl : i = 0 := (by omega); simp [coeffAt,h0])
  have hh : AnalyticAt ℂ r (g 0) := by rwa [h0]
  refine ⟨fun z => b z ^ N * r (g z),(hb.pow _).mul (hh.comp hg),?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h0] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually eq,he] with z hz hez
  simp only [sub_zero,pow_one] at hez
  rw [hz,hez,mul_pow,mul_assoc]

theorem approx_jet {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hz : p.coeff 0 = 0) (s : ℂ) {l N : ℕ} (hl : l < N) :
    ((approx φ N p).coeff l).eval s = coeffAt (fun v => φ (fibre p s v)) l := by
  have h0 : fibre p s 0 = 0 := by rw [origin,hz,eval_zero]
  have ha := (entire p s).analyticAt 0
  have hh : AnalyticAt ℂ φ (fibre p s 0) := by rwa [h0]
  rw [← jet]
  symm
  apply (vanish (n := N) (hh.comp ha) ((entire _ _).analyticAt 0)).mpr _ l hl
  obtain ⟨r,hr,eq⟩ := compose_trunc hφ ha h0 N
  refine ⟨r,hr,?_⟩
  filter_upwards [eq] with v hv
  rw [eval_approx]
  exact hv

/-- The coefficient in v of order l is computed from the first l+1
terms of the outer Taylor series. -/
def row (φ : ℂ → ℂ) (p : Two) (l : ℕ) : ℂ[X] :=
  (approx φ (l+1) p).coeff l

theorem stable {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hz : p.coeff 0 = 0) {l N : ℕ} (hl : l < N) :
    (approx φ N p).coeff l = row φ p l := by
  apply Polynomial.funext
  intro s
  rw [row,approx_jet hφ hz s hl,approx_jet hφ hz s (Nat.lt_succ_self l)]

theorem graded.row (hp : graded a p) (φ : ℂ → ℂ) (l : ℕ) :
    (Bands.row φ p l).natDegree ≤ l*a := hp.approx φ (l+1) l

def segment (B : ℕ → ℂ[X]) (J : ℕ) : Two :=
  ∑ j ∈ Finset.range (J+1), C (B j) * X^j

theorem segment_coeff (B : ℕ → ℂ[X]) (J l : ℕ) :
    (segment B J).coeff l = if l ≤ J then B l else 0 := by
  simp [segment,finsetSum_coeff]

theorem graded_segment {B : ℕ → ℂ[X]} (J : ℕ)
    (hB : ∀ j ≤ J, (B j).natDegree ≤ j*a) : graded a (segment B J) := by
  intro j
  rw [segment_coeff]
  split
  · exact hB _ ‹_›
  · simp

theorem segment_eval (B : ℕ → ℂ[X]) (J : ℕ) (s v : ℂ) :
    fibre (segment B J) s v =
      ∑ j ∈ Finset.range (J+1), (B j).eval s * v^j := by
  change eval₂ (evalRingHom s) v _ = _
  simp [segment,eval₂_finsetSum,eval₂_mul]

def cut (φ : ℂ → ℂ) (p : Two) (J : ℕ) := segment (row φ p) J

theorem graded.cut (hp : graded a p) (φ : ℂ → ℂ) (J : ℕ) :
    graded a (Bands.cut φ p J) := graded_segment J fun j _ => hp.row φ j

theorem cut_zero {φ : ℂ → ℂ} (hφ : φ 0 = 0) (p : Two) (J : ℕ) :
    (cut φ p J).coeff 0 = 0 := by
  simp [cut,segment_coeff,row,approx,coeffAt,hφ]

theorem cut_agrees {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hz : p.coeff 0 = 0)
    (s : ℂ) (J : ℕ) :
    fibre (cut φ p J) s = fun v =>
      ∑ j ∈ Finset.range (J+1), coeffAt (fun x => φ (fibre p s x)) j * v^j := by
  funext v
  rw [cut,segment_eval]
  exact Finset.sum_congr rfl fun j _ => by rw [row,approx_jet hφ hz s (Nat.lt_succ_self _)]

end Bands
end TQ
end
