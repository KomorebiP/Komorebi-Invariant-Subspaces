module
public import FirstRecovery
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


variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

variable {b v : ℝ} (hC : 1 ≤ C)

theorem last_flag (hl : L ≤ H) (hb : 1 ≤ b) (hv : 0 ≤ v)
    (ha : Both (fun i j => joint d ((c.basis hρ).step d) (basis H σ i j)) b)
    (hu : Both (fun i j => joint d ((c.basis hρ).step d) (inv (basis H σ) i j)) b)
    (hf : Both (fun i j => if i.val ≤ L ∧ j.val = H then
      joint d ((c.basis hρ).step d) (inv (basis H σ) i j) else 0) v) :
    ∃ f : Flag (transFront P hC) (Set.Ici (L*d+d)),
      ∀ i, i/d = H → f.leakage i * f.H.cap ≤ v*b := by
  have hd := c.pos.trans P.data.larger
  have ht := step_inside c hρ P.data.larger.le
  let t := (c.basis hρ).step d
  let A := basis H σ
  let B := inv A
  have pos : 0 < b*1 := mul_pos (one_pos.trans_le hb) one_pos
  let G := rowsOf hd (mat_local t A) pos (mat_bound hd ht A hb ha)
  let U := rowsOf hd (mat_local t B) pos (mat_bound hd ht B hb hu)
  let G' := revRows hd (mat_local t A) pos (mat_bound hd ht A hb ha)
  let U' := revRows hd (mat_local t B) pos (mat_bound hd ht B hb hu)
  obtain ⟨r,hr,h⟩ := read_after_bound P A hb ha hC
  let K := rowsOf hd ((local_read P).mul (mat_local t A)) hr h
  let K' := revRows hd ((local_read P).mul (mat_local t A)) hr h
  have g : G.linear = asSeq d (mat t A) := rowsOf_linear _ _ _ _
  have u : U.linear = asSeq d (mat t B) := rowsOf_linear _ _ _ _
  have k : K.linear = asSeq d (readBack P * mat t A) := rowsOf_linear _ _ _ _
  have gr : Rev G G' := fun _ _ => rfl
  have ur : Rev U U' := fun _ _ => rfl
  have kr : Rev K K' := fun _ _ => rfl
  have e : U'.linear * G'.linear = 1 := by
    apply rev_inverse gr ur
    rw [g,u]
    exact flat_inverse hd ht _ _ (inverse (basis_upper H σ)).1
  have eq : G'.linear = K'.linear * (transFront P hC).linear := by
    apply Eq.symm
    apply rev_product (front_rev P hC) kr gr
    have stable' : ∀ x, Supported d x → Supported d (mat t A x) :=
      fun _ hx => action_preserves ht A hx
    rw [g,k,front_linear,asSeq_mul stable',← mul_assoc,redo,one_mul]
  have support : ∀ i ∈ Set.Ici (L*d+d), ∀ j ∉ Set.Ici (L*d+d), K'.A i j = 0 := by
    intro i hi j hj
    have h₁ : j/d < L+1 := (Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [Nat.succ_mul];exact not_le.mp hj)
    have h₂ : L+1 ≤ i/d := (Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.succ_mul];exact hi)
    exact (tri_last P).entry hd (h₁.trans_le h₂)
  let f : Flag (transFront P hC) (Set.Ici (L*d+d)) := ⟨U',G',K',e,eq,support⟩
  refine ⟨f,fun i hi => ?_⟩
  have le : f.leakage i ≤ v := by
    refine leakage_subset f i v ?_
    intro s hs hn
    exact last_leak hd ht B hv hf hl hi s (fun j hj => not_le.mp (hs j hj)) _ hn
  have cap : f.H.cap = b := mul_one b
  rw [cap]
  exact mul_le_mul_of_nonneg_right le (one_pos.trans_le hb).le

end Block
end Krylov
end TQ.Bands
end
