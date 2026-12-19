import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Complex.Basic

/- Finite calculations from the worked examples. The main results and
the logarithmic example are proved in the separate paper development. -/
noncomputable section
namespace Worked

-- Section 1. The three heights at j = 4.
theorem shrinking :
    (1 / (2:ℝ)^4 = 1/16) ∧ (1/4 : ℝ)^2 = 1/16 ∧ (1 / (2:ℝ)^0 = 1) := by
  norm_num

-- Section 2. Each of the four inputs is the mean on a quarter.
def low (a b c d : ℝ) := 0*a + b/4 + c/4 + d/2
def high (a b c d : ℝ) := a/2 + b/4 + c/4 + 0*d

theorem averages :
    (low 1 1 1 1 = 1 ∧ high 1 1 1 1 = 1) ∧
    (∀ a b c d, (low a b c d + high a b c d) / 2 = (a+b+c+d)/4) := by
  refine ⟨by norm_num [low, high], ?_⟩
  intro a b c d
  unfold low high
  ring

theorem input_bounds (a b c d m : ℝ)
    (ha : -m ≤ a ∧ a ≤ m) (hb : -m ≤ b ∧ b ≤ m)
    (hc : -m ≤ c ∧ c ≤ m) (hd : -m ≤ d ∧ d ≤ m) :
    (-m ≤ low a b c d ∧ low a b c d ≤ m) ∧
    (-m ≤ high a b c d ∧ high a b c d ≤ m) := by
  unfold low high
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem step :
    low 3 2 2 1 = 3/2 ∧ high 3 2 2 1 = 5/2 ∧
    high 3 2 2 1 / 2 = 5/4 ∧ (1 + 1/4 : ℝ) = 3/4 + 1/2 ∧
    ((3 + 2 + 2*2 + 2*1)/4 : ℝ) = 11/4 ∧
    (low 3 2 2 1 + 2*high 3 2 2 1)/2 = 13/4 ∧
    ((2*3 + 2*2 + 2 + 1)/4 : ℝ) = 13/4 := by
  norm_num [low, high]

theorem cutoffs :
    (2+14:ℝ) = 4^2 ∧ (2+62:ℝ) = 8^2 ∧
    (2/4:ℝ) = 1/2 ∧ (2/8:ℝ) = 1/4 := by
  norm_num

-- Section 3. Operators work on cell values and the pairing is bilinear.
def pair (v w : ℂ × ℂ) : ℂ := v.1 * w.1 / 3 + 2 * v.2 * w.2 / 3
def shift (v : ℂ × ℂ) : ℂ × ℂ := (v.2, 0)
def adj (w : ℂ × ℂ) : ℂ × ℂ := (0, w.1 / 2)

theorem transpose (v w : ℂ × ℂ) :
    pair (shift v) w = pair v (adj w) ∧ pair (shift v) w = v.2 * w.1 / 3 ∧
    shift (shift v) = (0, 0) := by
  simp only [pair, shift, adj]
  refine ⟨?_, ?_, trivial⟩ <;> ring

theorem transpose_values :
    (1/3:ℝ)/(2/3) = 1/2 ∧ (2/3:ℝ)*(1/2)/(1/3) = 1 ∧
    pair (shift (0,3)) (6,0) = 6 ∧ pair (0,3) (adj (6,0)) = 6 := by
  norm_num [pair, shift, adj]

theorem word_counts (a b : ℝ) (ha : a / 8 ≤ 16 / 64) (hb : b / 8 ≤ 16 / 64) :
    a ≤ 2 ∧ b ≤ 2 ∧ 12 ≤ 16 - (a + b) := by
  constructor
  · linarith
  constructor <;> linarith

theorem margin (base e₁ e₂ μ : ℝ) (hb : μ/2 ≤ base)
    (h₁ : e₁ ≤ μ/8) (h₂ : e₂ ≤ μ/8) :
    μ/4 ≤ base - e₁ - e₂ := by linarith

-- Section 4. A rank-one return between the unequal cells.
def x : ℂ × ℂ := (0,1)
def g : ℂ × ℂ := (1,0)
def P (ε : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := shift v + (ε * pair v g) • x

theorem feedback (ε : ℂ) (v : ℂ × ℂ) :
    P ε v = (v.2, ε*v.1/3) ∧ P ε (P ε v) = (ε/3) • v := by
  constructor
  · apply Prod.ext <;> simp [P, x, pair, g, shift]
    ring
  · apply Prod.ext <;> simp [P, x, pair, g, shift] <;> ring

theorem eigenvector (ε lam : ℂ) (h : lam^2 = ε/3) :
    ((1, lam) : ℂ × ℂ) ≠ (0,0) ∧ P ε (1, lam) = lam • ((1, lam) : ℂ × ℂ) := by
  constructor
  · simp
  · rw [(feedback ε (1, lam)).1]
    apply Prod.ext <;> simp [← h, pow_two]

theorem eigenvalues (ε lam : ℂ) :
    (∃ v : ℂ × ℂ, v ≠ 0 ∧ P ε v = lam • v) ↔ lam^2 = ε/3 := by
  constructor
  · rintro ⟨⟨a,b⟩, hv, h⟩
    rw [(feedback ε (a,b)).1] at h
    have hb : b = lam * a := congrArg Prod.fst h
    have ha : ε * a / 3 = lam * b := congrArg Prod.snd h
    have hn : a ≠ 0 := by
      intro h0
      apply hv
      rw [hb, h0, mul_zero]
      rfl
    apply mul_right_cancel₀ hn
    calc
      lam^2 * a = lam * b := by rw [hb]; ring
      _ = ε * a / 3 := ha.symm
      _ = ε / 3 * a := by ring
  · exact fun h => ⟨(1,lam), eigenvector ε lam h⟩

theorem moments :
    pair x g = 0 ∧ pair (shift x) g = 1/3 ∧ shift (shift x) = (0,0) := by
  norm_num [pair,x,g,shift]

theorem real_roots :
    (1/10:ℂ)^2 = (3/100)/3 ∧ (-1/10:ℂ)^2 = (3/100)/3 := by
  norm_num

theorem imaginary_roots :
    ((1+Complex.I)/10)^2 = (3*Complex.I/50)/3 ∧
    (-((1+Complex.I)/10))^2 = (3*Complex.I/50)/3 := by
  have hi : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  constructor <;> ring_nf <;> rw [hi] <;> ring

-- Section 5. Two stages of the faster schedule and the sample grid.
def size (d : ℕ) : ℕ := d + 1 + d * max 2 d

theorem stages :
    size 1 = 4 ∧ size (size 1) = 21 ∧ 21^3 = (9261:ℕ) ∧
    7^3 = (343:ℕ) ∧ (343:ℕ) < 9261 := by decide

theorem grid :
    (∀ j : Fin 5, (8 + j.val * 8 / 4 : ℕ) = 8 + 2*j.val) ∧
    (8 / (4 * 4) : ℝ) = 1/2 ∧
    (∀ b : ℝ, b = 0 ∨ b = 8 ∨ b = 10 ∨ b = 14 →
      (2 ≤ 12 - b ∨ 2 ≤ b - 12) ∧ 2 ≤ 16 - b) := by
  refine ⟨by decide, by norm_num, ?_⟩
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl <;> norm_num

theorem factor_bound (s N d e : ℝ) (hN : 1 ≤ N) (hd : 0 ≤ d)
    (hsep : s ≤ 4*N*d) (ht : e ≤ d + 3*s) : e ≤ 20*N*d := by
  have h : d ≤ N * d := by simpa using mul_le_mul_of_nonneg_right hN hd
  linarith

end Worked

#print axioms Worked.shrinking
#print axioms Worked.averages
#print axioms Worked.input_bounds
#print axioms Worked.step
#print axioms Worked.cutoffs
#print axioms Worked.transpose
#print axioms Worked.transpose_values
#print axioms Worked.word_counts
#print axioms Worked.margin
#print axioms Worked.feedback
#print axioms Worked.eigenvector
#print axioms Worked.eigenvalues
#print axioms Worked.moments
#print axioms Worked.real_roots
#print axioms Worked.imaginary_roots
#print axioms Worked.stages
#print axioms Worked.grid
#print axioms Worked.factor_bound
