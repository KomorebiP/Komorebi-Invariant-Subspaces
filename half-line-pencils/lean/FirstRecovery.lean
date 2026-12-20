module
public import FlagProducts
@[expose] public section
open Filter Metric Polynomial
open scoped Topology Polynomial
noncomputable section
namespace TQ.Bands
open MatchSpace Orbit Shift Separation
set_option maxHeartbeats 600000
namespace Krylov
open Jet
namespace Block
variable {C M D η : ℝ} {u : ℕ → ℝ} {Ω : ℂ → ℂ} {δ β ρ ε τ ξ : ℝ} {L H d : ℕ} {σ : ℕ → ℂ}



open scoped Classical in
theorem leakage_subset {W : Rows} {I : Set ℕ} (F : Flag W I) (i : ℕ)
    (v : ℝ) (h : ∀ s : Finset ℕ, (∀ k ∈ s, k ∉ I) → s ⊆ Finset.range (F.G.width i) →
      ∑ k ∈ s, ‖F.G.A i k‖ ≤ v) : F.leakage i ≤ v :=
  h _ (fun _ hk => (Finset.mem_filter.mp hk).2) (Finset.filter_subset _ _)
variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

variable {b v : ℝ} (hC : 1 ≤ C)

theorem first_flag (hb : 1 ≤ b) (hv : 0 ≤ v)
    (ha : Both (fun i j => joint d ((c.basis hρ).step d) (basis H σ i j)) b)
    (hu : Both (fun i j => joint d ((c.basis hρ).step d) (inv (basis H σ) i j)) b)
    (hf : Both (fun i j => if i.val = 0 ∧ L ≤ j.val then
      joint d ((c.basis hρ).step d) (basis H σ i j) else 0) v) :
    ∃ f : Flag (backRows P hC) (Set.Iio (L*d)),
      ∀ i < d, f.leakage i * f.H.cap ≤ v*b := by
  have hd := c.pos.trans P.data.larger
  have ht := step_inside c hρ P.data.larger.le
  let t := (c.basis hρ).step d
  let A := basis H σ
  let B := inv A
  have pos : 0 < b*1 := mul_pos (one_pos.trans_le hb) one_pos
  let G := rowsOf hd (mat_local t A) pos (mat_bound hd ht A hb ha)
  let U := rowsOf hd (mat_local t B) pos (mat_bound hd ht B hb hu)
  obtain ⟨r,hr,h⟩ := make_after_bound P B hb hu hC
  let K := rowsOf hd ((mat_local t B).mul (local_make P)) hr h
  have g : G.linear = asSeq d (mat t A) := rowsOf_linear _ _ _ _
  have u : U.linear = asSeq d (mat t B) := rowsOf_linear _ _ _ _
  have k : K.linear = asSeq d (mat t B * make P) := rowsOf_linear _ _ _ _
  have e : G.linear * U.linear = 1 := by
    rw [g,u]
    exact flat_inverse hd ht _ _ (inverse (basis_upper H σ)).1
  have eq : U.linear = K.linear * (backRows P hC).linear := by
    rw [u,k,back_linear,asSeq_mul (make_inside P),mul_assoc,redo,mul_one]
  have support : ∀ i ∈ Set.Iio (L*d), ∀ j ∉ Set.Iio (L*d), K.A i j = 0 := by
    intro i hi j hj
    have h₁ := (Nat.div_lt_iff_lt_mul hd).mpr (show i < L*d from hi)
    have h₂ := (Nat.le_div_iff_mul_le hd).mpr
      (show L*d ≤ j from not_lt.mp hj)
    exact (tri_first P).entry hd (h₁.trans_le h₂)
  let f : Flag (backRows P hC) (Set.Iio (L*d)) := ⟨G,U,K,e,eq,support⟩
  refine ⟨f,fun i hi => ?_⟩
  have le : f.leakage i ≤ v := by
    refine leakage_subset f i v ?_
    intro s hs hn
    exact first_leak hd ht A hv hf hi s (fun j hj => not_lt.mp (hs j hj)) _ hn
  have cap : f.H.cap = b := mul_one b
  rw [cap]
  exact mul_le_mul_of_nonneg_right le (one_pos.trans_le hb).le

end Block
end Krylov
end TQ.Bands
end
