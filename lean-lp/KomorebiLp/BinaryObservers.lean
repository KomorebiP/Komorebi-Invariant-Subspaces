import KomorebiLp.ScalarFiber
import KomorebiLp.DenseApprox
import KomorebiLp.Propagation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.BigOperators.Fin

/-! Average weights and reassembled primal tests along finite endpoint paths. -/

namespace KomorebiLp.BinaryObservers

open scoped BigOperators

def Path : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × Path k

instance pathFintype : (k : ℕ) → Fintype (Path k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    let : Fintype (Path k) := pathFintype k
    exact inferInstanceAs (Fintype (Bool × Path k))

theorem card_path (k : ℕ) : Fintype.card (Path k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool × Path k) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

noncomputable def weight (k : ℕ) (_s : Path k) : ℝ := 1 / (2 : ℝ) ^ k

theorem weight_pos (k : ℕ) (s : Path k) : 0 < weight k s := by unfold weight; positivity

theorem weight_sum (k : ℕ) : ∑ s : Path k, weight k s = 1 := by
  change (∑ _s : Path k, (1 : ℝ) / 2 ^ k) = 1
  rw [Finset.sum_const, Finset.card_univ, card_path, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_div]
  exact mul_inv_cancel₀ (by positivity)

noncomputable def avg (k : ℕ) (f : Path k → ℝ) := Fibers.mean (weight k) f

theorem avg_zero (f : Path 0 → ℝ) : avg 0 f = f () := by
  let : Unique (Path 0) := inferInstanceAs (Unique Unit)
  change (∑ s : Path 0, (1 / (2 : ℝ) ^ (0 : ℕ)) * f s) = _
  simp only [pow_zero, div_one, one_mul]
  exact Fintype.sum_unique f

theorem avg_succ (k : ℕ) (f : Path (k + 1) → ℝ) :
    avg (k + 1) f = (avg k (fun s => f (false, s)) + avg k (fun s => f (true, s))) / 2 := by
  change (∑ a : Bool × Path k, (1 / (2 : ℝ) ^ (k + 1)) * f a) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  unfold avg Fibers.mean weight
  simp_rw [show (1 : ℝ) / (2 ^ k * 2) = (1 / 2) * (1 / 2 ^ k) by ring,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Append the branch taken at the bottom of a path whose first component is at the top. -/
def terminal : (k : ℕ) → Path k → Bool → Path (k + 1)
  | 0, _, b => (b, ())
  | k + 1, s, b => ((s : Bool × Path k).1, terminal k (s : Bool × Path k).2 b)

theorem avg_terminal (k : ℕ) (f : Path (k + 1) → ℝ) :
    avg (k + 1) f = (avg k (fun s => f (terminal k s false)) + avg k (fun s => f (terminal k s true))) / 2 := by
  induction k with
  | zero => simp only [avg_succ 0 f, avg_zero, terminal]
  | succ k ih =>
    rw [avg_succ (k + 1) f, ih, ih]
    simp only [avg_succ k, terminal]
    ring

theorem terminal_avg_le (k : ℕ) (f : Path (k + 1) → ℝ) (hf : ∀ s, 0 ≤ f s) (b : Bool) :
    avg k (fun s => f (terminal k s b)) ≤ 2 * avg (k + 1) f := by
  have hn (j : Bool) : 0 ≤ avg k (fun s => f (terminal k s j)) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (weight_pos k s).le (hf _)
  rw [avg_terminal]
  cases b <;> linarith [hn false, hn true]

section Observers

open scoped ENNReal

variable {𝕜 : Type*} [RCLike 𝕜]
variable (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace 𝕜 (V n)]
variable (up : ∀ n, Bool → (V n →L[𝕜] V (n + 1)))

noncomputable def join (n : ℕ) (x y : V n) : V (n + 1) :=
  ((1 / 2 : ℝ) : 𝕜) • (up n false x + up n true y)

noncomputable def reassemble (n : ℕ) : (k : ℕ) → (Path k → V n) → V (n + k)
  | 0, f => f ()
  | k + 1, f => join V up (n + k) (reassemble n k (fun s => f (false, s)))
    (reassemble n k (fun s => f (true, s)))

def restrict (n : ℕ) : (k : ℕ) → (V (n + k) →L[𝕜] 𝕜) → Path k → (V n →L[𝕜] 𝕜)
  | 0, φ, _ => φ
  | k + 1, φ, s => restrict n k (φ.comp (up (n + k) (s : Bool × Path k).1)) (s : Bool × Path k).2

theorem reassemble_pairing (n : ℕ) (k : ℕ) (φ : V (n + k) →L[𝕜] 𝕜) (f : Path k → V n) :
    RCLike.re (φ (reassemble V up n k f)) = avg k (fun s => RCLike.re (restrict V up n k φ s (f s))) := by
  induction k with
  | zero => rw [avg_zero]; rfl
  | succ k ih =>
    rw [reassemble, join, map_smul, map_add, smul_eq_mul, RCLike.re_ofReal_mul, map_add]
    have hleft := ih (φ.comp (up (n + k) false)) (fun s => f (false, s))
    have hright := ih (φ.comp (up (n + k) true)) (fun s => f (true, s))
    rw [avg_succ]
    change (1 / 2 : ℝ) *
      (RCLike.re ((φ.comp (up (n + k) false)) (reassemble V up n k (fun s => f (false, s)))) +
      RCLike.re ((φ.comp (up (n + k) true)) (reassemble V up n k (fun s => f (true, s))))) = _
    rw [hleft, hright]
    simp only [restrict]
    ring

theorem reassemble_norm_pow (r : ℝ) (hjoin : ∀ n (x y : V n),
      ‖join V up n x y‖ ^ r = (‖x‖ ^ r + ‖y‖ ^ r) / 2)
    (n k : ℕ) (f : Path k → V n) :
    ‖reassemble V up n k f‖ ^ r = avg k (fun s => ‖f s‖ ^ r) := by
  induction k with
  | zero => rw [avg_zero]; rfl
  | succ k ih => rw [reassemble, hjoin, ih, ih, avg_succ]

private theorem exists_norming_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : E →L[𝕜] 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖φ‖ ≤ RCLike.re (φ x) + ε := by
  by_cases hφ : φ = 0
  · exact ⟨0, by simp, by simpa [hφ] using hε.le⟩
  have hn := norm_pos_iff.mpr hφ
  let c := ‖φ‖⁻¹
  let ψ := (c : 𝕜) • φ
  have hψ : ‖ψ‖ = 1 := by
    change ‖(c : 𝕜) • φ‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'
  let η := min (1 / 2 : ℝ) (ε / ‖φ‖)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε hn)
  have hη' : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hd : Dense (↑(⨆ _ : ℕ, (⊤ : Submodule 𝕜 E)) : Set E) := by simp
  obtain ⟨_, x, _, hx, he⟩ := DenseApprox.norming_vector_in_stage
    (fun _ : ℕ => (⊤ : Submodule 𝕜 E)) (fun _ _ _ => le_rfl) hd ψ hψ hη hη'
  refine ⟨x, hx, ?_⟩
  change 1 - η < RCLike.re (((c : 𝕜) • φ) x) at he
  rw [smul_apply, smul_eq_mul, RCLike.re_ofReal_mul] at he
  have hmul := mul_lt_mul_of_pos_right he hn
  have hc : c * ‖φ‖ = 1 := inv_mul_cancel₀ hn.ne'
  rw [mul_right_comm c _ _, hc, one_mul] at hmul
  have hηbound : η * ‖φ‖ ≤ ε := (le_div_iff₀ hn).mp (min_le_right _ _)
  calc
    ‖φ‖ ≤ (1 - η) * ‖φ‖ + ε := by nlinarith
    _ ≤ _ := add_le_add hmul.le le_rfl

/-- The mean norm of the restricted functionals is bounded by the original norm. -/
theorem avg_restrict_norm (r : ℝ) (hr : 1 ≤ r) (hjoin : ∀ n (x y : V n),
      ‖join V up n x y‖ ^ r = (‖x‖ ^ r + ‖y‖ ^ r) / 2)
    (n k : ℕ) (φ : V (n + k) →L[𝕜] 𝕜) : avg k (fun s => ‖restrict V up n k φ s‖) ≤ ‖φ‖ := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  choose f hf hnorm using (fun s => exists_norming_approx (restrict V up n k φ s) hε)
  have hmean : avg k (fun _ => ε) = ε := by
    change (∑ s : Path k, weight k s * ε) = ε
    rw [← Finset.sum_mul, weight_sum, one_mul]
  have hunit : ‖reassemble V up n k f‖ ≤ 1 := by
    have he : ‖reassemble V up n k f‖ ^ r ≤ 1 := by
      rw [reassemble_norm_pow V up r hjoin]
      calc
        _ ≤ avg k (fun _ => 1) := Fibers.mean_mono _ _ _
          (fun s => (weight_pos k s).le) fun s => Real.rpow_le_one (norm_nonneg _) (hf s) (by linarith)
        _ = 1 := by simpa only [avg, Fibers.mean, mul_one] using weight_sum k
    have hi := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) he (by positivity : 0 ≤ r⁻¹)
    simpa only [Real.rpow_rpow_inv (norm_nonneg _) (by linarith : r ≠ 0), Real.one_rpow] using hi
  calc
    _ ≤ avg k (fun s => RCLike.re (restrict V up n k φ s (f s)) + ε) :=
      Fibers.mean_mono _ _ _ (fun s => (weight_pos k s).le) hnorm
    _ = RCLike.re (φ (reassemble V up n k f)) + ε := by
      change Fibers.mean (weight k) _ = _
      rw [Fibers.mean_add]
      change avg k (fun s => RCLike.re (restrict V up n k φ s (f s))) + avg k (fun _ => ε) = _
      rw [← reassemble_pairing V up n k φ f, hmean]
    _ ≤ _ := add_le_add ((RCLike.re_le_norm _).trans
      ((φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hunit))) le_rfl

/-- The one-vector reweighting test applies at arbitrary finite depth. -/
theorem dual_bad_mass (r : ℝ) (hr : 1 ≤ r) (hjoin : ∀ n (x y : V n),
      ‖join V up n x y‖ ^ r = (‖x‖ ^ r + ‖y‖ ^ r) / 2) :
    ∃ η > (0 : ℝ), ∀ (n k : ℕ) (φ : V (n + k) →L[𝕜] 𝕜) (v : V n), ‖φ‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η ≤ RCLike.re (φ (reassemble V up n k (fun _ => v))) →
      Fibers.mass (weight k) (fun s => RCLike.re (restrict V up n k φ s v) ≤ 1 / 2) ≤ 1 / 16 := by
  obtain ⟨η, hη, htest⟩ := ScalarFiber.dual_bad_mass_of_weights r hr
  refine ⟨η, hη, fun n k φ v hφ hv hnear => ?_⟩
  let z (s : Path k) := RCLike.re (restrict V up n k φ s v)
  have hmean : 1 - η ≤ avg k z := by
    rw [← reassemble_pairing V up n k φ (fun _ => v)]
    exact hnear
  refine htest (Path k) (weight k) z (fun s => (weight_pos k s).le) (weight_sum k) hmean ?_
  intro a ha₀ _ha₁
  let f (s : Path k) := (a s : 𝕜) • v
  have hp : avg k (fun s => a s * z s) = RCLike.re (φ (reassemble V up n k f)) := by
    rw [reassemble_pairing V up n k φ f]
    simp [avg, z, f, map_smul, smul_eq_mul]
  have hn : ‖reassemble V up n k f‖ ^ r ≤ avg k (fun s => a s ^ r) := by
    rw [reassemble_norm_pow V up r hjoin]
    exact Fibers.mean_mono _ _ _ (fun s => (weight_pos k s).le) fun s => by
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by linarith)
      rw [show f s = (a s : 𝕜) • v by rfl, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (ha₀ s)]
      exact mul_le_of_le_one_right (ha₀ s) hv
  have hn' : ‖reassemble V up n k f‖ ≤ (avg k (fun s => a s ^ r)) ^ (1 / r) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hn (by positivity : 0 ≤ 1 / r)
    rwa [one_div, Real.rpow_rpow_inv (norm_nonneg _) (by linarith : r ≠ 0), ← one_div] at h
  change avg k (fun s => a s * z s) ≤ (avg k (fun s => a s ^ r)) ^ (1 / r)
  rw [hp]
  exact (RCLike.re_le_norm _).trans (((φ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hφ)).trans hn')

end Observers

section Projections

variable {𝕜 : Type*} [RCLike 𝕜]
variable (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace 𝕜 (V n)]
variable (down : ∀ n, Bool → (V (n + 1) →L[𝕜] V n))

def project (n : ℕ) : (k : ℕ) → V (n + k) → Path k → V n
  | 0, x, _ => x
  | k + 1, x, s => project n k (down (n + k) (s : Bool × Path k).1 x) (s : Bool × Path k).2

theorem avg_project_pow (r : ℝ) (hdown : ∀ n (x : V (n + 1)),
      (‖down n false x‖ ^ r + ‖down n true x‖ ^ r) / 2 ≤ ‖x‖ ^ r)
    (n k : ℕ) (x : V (n + k)) : avg k (fun s => ‖project V down n k x s‖ ^ r) ≤ ‖x‖ ^ r := by
  induction k with
  | zero => rw [avg_zero]; exact le_rfl
  | succ k ih =>
    rw [avg_succ]
    change (avg k (fun s => ‖project V down n k (down (n + k) false x) s‖ ^ r) +
      avg k (fun s => ‖project V down n k (down (n + k) true x) s‖ ^ r)) / 2 ≤ _
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)).trans (hdown (n + k) x)

theorem avg_project_norm (r : ℝ) (hr : 1 ≤ r) (hdown : ∀ n (x : V (n + 1)),
      (‖down n false x‖ ^ r + ‖down n true x‖ ^ r) / 2 ≤ ‖x‖ ^ r)
    (n k : ℕ) (x : V (n + k)) : avg k (fun s => ‖project V down n k x s‖) ≤ ‖x‖ := by
  have hj : (avg k (fun s => ‖project V down n k x s‖)) ^ r ≤
      avg k (fun s => ‖project V down n k x s‖ ^ r) := by
    apply (convexOn_rpow hr).map_sum_le
    · exact fun s _ => (weight_pos k s).le
    · exact weight_sum k
    · exact fun s _ => norm_nonneg _
  have hmean : 0 ≤ avg k (fun s => ‖project V down n k x s‖) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (weight_pos k s).le (norm_nonneg _)
  exact (Real.rpow_le_rpow_iff hmean (norm_nonneg _) (by linarith : 0 < r)).mp
    (hj.trans (avg_project_pow V down r hdown n k x))

end Projections

section EndpointActions

variable {𝕜 : Type*} [RCLike 𝕜]
variable (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace 𝕜 (V n)]
variable (up : ∀ n, Bool → (V n →L[𝕜] V (n + 1)))
variable (down : ∀ n, Bool → (V (n + 1) →L[𝕜] V n))

abbrev EndAt (n : ℕ) := V n →L[𝕜] V n

def leafTree (n : ℕ) : (k : ℕ) → (Path k → EndAt (𝕜 := 𝕜) V n) →
    Propagation.Leaves (EndAt (𝕜 := 𝕜) V) n k
  | 0, a => a ()
  | k + 1, a => (leafTree n k (fun s => a (false, s)), leafTree n k (fun s => a (true, s)))

theorem leafTree_admissible (P : ∀ n, EndAt (𝕜 := 𝕜) V n → Prop)
    (n k : ℕ) (f : Path k → EndAt (𝕜 := 𝕜) V n) (h : ∀ s, P n (f s)) :
    Propagation.admissible P n k (leafTree V n k f) := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    exact ⟨ih (fun s => f (false, s)) (fun s => h (false, s)), ih (fun s => f (true, s)) (fun s => h (true, s))⟩

theorem assemble_pairing (split : ∀ n, EndAt (𝕜 := 𝕜) V n → EndAt (𝕜 := 𝕜) V n → EndAt (𝕜 := 𝕜) V (n + 1))
    (hsplit : ∀ n (A B : EndAt (𝕜 := 𝕜) V n) x,
      split n A B x = join V up n (A (down n false x)) (B (down n true x)))
    (n k : ℕ) (A : Path k → EndAt (𝕜 := 𝕜) V n) (x : V (n + k)) (φ : V (n + k) →L[𝕜] 𝕜) :
    RCLike.re (φ (Propagation.assemble split n k (leafTree V n k A) x)) =
      avg k (fun s => RCLike.re (restrict V up n k φ s (A s (project V down n k x s)))) := by
  induction k with
  | zero => rw [avg_zero]; rfl
  | succ k ih =>
    rw [Propagation.assemble, hsplit, join, map_smul, map_add, smul_eq_mul, RCLike.re_ofReal_mul, map_add, avg_succ]
    change (1 / 2 : ℝ) * (
      RCLike.re ((φ.comp (up (n + k) false)) (Propagation.assemble split n k
        (leafTree V n k (fun s => A (false, s))) (down (n + k) false x))) +
      RCLike.re ((φ.comp (up (n + k) true)) (Propagation.assemble split n k
        (leafTree V n k (fun s => A (true, s))) (down (n + k) true x)))) = _
    rw [ih, ih]
    simp only [restrict, project]
    ring

end EndpointActions

end KomorebiLp.BinaryObservers
