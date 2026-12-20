module
public import ConjugatedPowers
@[expose] public section
open Filter Metric
open scoped Topology
noncomputable section
namespace TQ
set_option maxHeartbeats 900000
namespace MatchSpace
open Orbit


open Shift Separation
open scoped Polynomial
variable {p n : ℕ} {l a : ℕ → ℝ} {w : Shift.Space} {x : Seq} {β M b : ℝ}
  {s t : Finset ℕ}

def Contractive (A : Module.End ℂ Seq) :=
  ∀ {w : Shift.Space} {x : Seq} {M : ℝ}, Bound w x M → Bound w (A x) M

def Endpoints (A : Module.End ℂ Seq) :=
  (∀ x : Seq, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖A x i‖ ≤ 1) ∧
  (∀ x : Seq, (∀ n, ∑ i ∈ Finset.range n, ‖x i‖ ≤ 1) →
    ∀ n, ∑ i ∈ Finset.range n, ‖A x i‖ ≤ 1)

theorem Contractive.endpoints {A : Module.End ℂ Seq} (h : Contractive A) : Endpoints A := by
  constructor
  · intro x hx i
    let w := Shift.embed (fun j => if j = i then (1:ℂ) else 0) 1 (fun _ => by split <;> simp)
    have e (j) : ‖w j‖ = if j = i then (1:ℝ) else 0 := by
      change ‖if j = i then (1:ℂ) else 0‖ = _
      split <;> simp
    have t : Bound w x 1 := by
      intro σ hi m
      calc
        _ ≤ ∑ j ∈ Finset.range m, ‖w (σ j)‖ := Finset.sum_le_sum
          (fun j _ => mul_le_of_le_one_left (norm_nonneg _) (hx _))
        _ = ∑ j ∈ (Finset.range m).image σ, ‖w j‖ := (Finset.sum_image (f := fun j => ‖w j‖) (s := Finset.range m) hi.injOn).symm
        _ ≤ 1 := by simp only [e,Finset.sum_ite_eq']; split <;> simp
    have ht := h t id Function.injective_id (i+1)
    simpa [e,mul_ite] using ht
  · intro x hx n
    let w := Shift.embed (fun _ => (1:ℂ)) 1 (fun _ => by simp)
    have e (j) : ‖w j‖ = 1 := norm_one
    have t : Bound w x 1 := fun σ _ m => by simpa [e] using hx m
    simpa [e] using h t id Function.injective_id n

theorem forward_bound (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (hn : p ≤ n) (h : Bound w x M) :
    Bound w ((forward l p ^ n) x) (size l p n * M) := by
  intro σ hi m
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left m n)) (fun _ _ _ => by positivity))
  rw [Finset.sum_range_add,Finset.sum_eq_zero (s := Finset.range n)
    (f := fun i => ‖(forward l p ^ n) x i‖ * ‖w (σ i)‖)
    (fun i hi => by rw [forward_zero _ _ _ _ _ (Finset.mem_range.mp hi),norm_zero,zero_mul]),
    zero_add]
  have inj : Function.Injective (fun j => σ (n+j)) :=
    hi.comp (fun _ _ e => Nat.add_left_cancel e)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h _ inj m) (size_pos l p n).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show n+i=i+n by omega,forward_value hl,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (gain_pos hl _ _ _),mul_comm ‖x i‖,mul_assoc]
  exact mul_le_mul_of_nonneg_right (size_bound hl hd hp hn _) (by positivity)

def budget (P U : Rows) (l : ℕ → ℝ) (p n : ℕ) := P.cap * (size l p n * U.cap)
def mono (q : ℕ × ℂ) : ℂ[X] := Polynomial.C q.2 * Polynomial.X^q.1

theorem eval_mono (T : Module.End ℂ Seq) (q : ℕ × ℂ) (x : Seq) :
    Polynomial.aeval T (mono q) x = q.2 • (T^q.1) x := by
  rw [mono,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,Module.End.mul_apply,
    Module.algebraMap_end_apply]

theorem contract (P U : Rows) (hu : U.linear * P.linear = 1)
    (hl : ∀ i, 0 < l i) (hd : Tendsto l atTop (𝓝 0))
    (hp : 0 < p) (q : ℕ × ℂ) (hn : p ≤ q.1) (hq : ‖q.2‖ * budget P U l p q.1 ≤ 1) :
    Contractive (Polynomial.aeval (model P U l p) (mono q)) := by
  intro w x M h
  have hM : 0 ≤ M := by simpa using h _ Function.injective_id 0
  intro σ hi m
  rw [eval_mono,power_model P U hu l p (hp.trans_le hn)]
  have d := P.preserves (forward_bound hl hd hp hn (U.preserves h))
  simp only [Pi.smul_apply,norm_smul,mul_assoc,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (d σ hi m) (norm_nonneg q.2)).trans
  calc
    _ = ‖q.2‖ * budget P U l p q.1 * M := by simp [budget,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_left hM hq


/-- Separation with a finite family of polynomials on the original inputs.
The assumptions are the shift profile, the two changes of coordinates,
and finite head and tail reconstruction estimates. The bounds do not
depend on the particular pair in the admissible compact set. -/
theorem separate {L : ℕ} (hp : 0 < p) (ha : Profile a) (hβ : 0 < β)
    (hl : ∀ i, 0 < l i) (e : l =ᶠ[atTop] weight a β) (hM : 0 ≤ M)
    (P U V : Rows) (hu : U.linear * P.linear = 1) (hV : ∀ i j, V.A i j = P.A j i)
    (front : Recovers U s (Set.Iio L) b M) (back : Recovers V t (Set.Ici (L+p)) b M) :
    ∃ (test : Finset ℂ[X]) (μ : ℝ), 0 < μ ∧
      (∀ q ∈ test, Polynomial.X^p ∣ q ∧
        Contractive (Polynomial.aeval (model P U l p) q) ∧
        Endpoints (Polynomial.aeval (model P U l p) q)) ∧
      ∀ z ∈ admissible s t b M, ∃ q ∈ test,
        Summable (fun j => Polynomial.aeval (model P U l p) q z.1 j * z.2 j) ∧
        μ ≤ (bilinear (Polynomial.aeval (model P U l p) q z.1) z.2).re := by
  classical
  have hd := (ha.limit β).congr' e.symm
  obtain ⟨f,μ,hμ,hf,pass⟩ := transported hp ha hβ hl e hM U V front back
    (budget P U l p) (fun n => mul_pos P.pos (mul_pos (size_pos _ _ _) U.pos))
  refine ⟨f.image mono,μ,hμ,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hn,hb⟩ := hf i hi
    have d : Contractive (Polynomial.aeval (model P U l p) (mono i)) :=
      contract P U hu hl hd hp i hn hb
    exact ⟨dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _,d,d.endpoints⟩
  · intro z hz
    obtain ⟨i,hi,le⟩ := pass z hz
    obtain ⟨sm,eq⟩ := response_model U V P hu hV hl hd hp (hf i hi).1 hz
    rw [eq] at le
    refine ⟨mono i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_,?_⟩
    · simpa only [eval_mono,Pi.smul_apply,smul_eq_mul,mul_assoc] using sm.mul_left i.2
    · simpa only [eval_mono,Pi.smul_apply,smul_eq_mul,bilinear,mul_assoc,tsum_mul_left] using le

end MatchSpace
end TQ
end
