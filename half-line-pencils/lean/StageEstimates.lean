module
public import PowerEstimate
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


/-- A single choice of weights and physical data realizes the three
comparisons on blocks. The bridge ceiling precedes d, and any prescribed
initial list of moments can be retained. -/
theorem stage_estimates (hΩ : Differentiable ℂ Ω) (o : Old Ω) (hξ : 0 < ξ)
    (hε : 0 < ε) (N : ℕ) :
    ∃ β τ : ℝ, 0 < β ∧ 0 < τ ∧
    ∀ᶠ L : ℕ in atTop, ∃ H σ C, Diagonal (β/32) (min τ (1/L)) L H σ ∧ 1 ≤ C ∧
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i ∧ w i ≤ β) ∧ (∀ i < H, w i = β/32) ∧
      (∀ᶠ i in atTop, w i = β) ∧ ∀ᶠ J in atTop, H ≤ J ∧
      ∀ R : ℝ, 0 < R →
      ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ρ < ξ/4 ∧ ρ*R < 1 ∧
      ∀ᶠ n in atTop, ∃ c : Cut, c.m = o.p*(n+1) ∧
        c.P = o.P ∧ c.U = o.U ∧ c.massAt = mass o.l o.p 0 ∧
        ∀ η₀ : ℝ, 0 < η₀ → ∃ η : ℝ, 0 < η ∧ η < η₀ ∧ η*β < 1 ∧
        ∀ᶠ d in atTop, 0 < amp η ρ d ∧ N+1+maxOrder (coupling H β σ) H < d ∧
          ∀ start ≥ H, ∃ P : Physical o L H σ J w β (min ε 1) C ξ c ρ hρ η d start,
            First P ∧ Second P := by
  obtain ⟨s,M,hs,hM,hp⟩ := uniform_powers o (zero_lt_one : (0:ℝ) < 1)
  let τ := ξ/4/M
  let β := ξ/64
  have hτ : 0 < τ := by unfold τ;positivity
  have hβ : 0 < β := by unfold β;positivity
  have hb : β < ξ/32 := by unfold β;linarith
  refine ⟨β,τ,hβ,hτ,?_⟩
  filter_upwards [physical_step hΩ o hβ (lt_min hε zero_lt_one) hτ hξ] with l hl
  obtain ⟨H,σ,C,diag,hC,step⟩ := hl
  have hcp : 0 < C := one_pos.trans_le hC
  let w : ℕ → ℝ := fun i => if i < H then β/32 else if i = H then β/2/C else β
  have hw (i) : 0 < w i ∧ w i ≤ β := by
    unfold w
    split_ifs
    · exact ⟨by positivity,by linarith⟩
    · exact ⟨by positivity,(div_le_self (by positivity) hC).trans (by linarith)⟩
    · exact ⟨hβ,le_rfl⟩
  have he (i) (hi : i < H) : w i = β/32 := by simp [w,hi]
  have hH : w H * C ≤ β := by
    simp only [w,lt_self_iff_false,ite_false,ite_true,div_mul_cancel₀ _ hcp.ne']
    linarith
  have late : ∀ᶠ i in atTop, w i = β := by
    filter_upwards [eventually_gt_atTop H] with i hi
    simp [w,hi.ne',hi.not_gt]
  refine ⟨H,σ,C,diag,hC,w,hw,he,late,?_⟩
  filter_upwards [step w (fun i => (hw i).1) he late] with J hj
  refine ⟨hj.1,?_⟩
  intro R hR
  obtain ⟨ρ,hρ,hr,hsmall,cuts⟩ := hj.2 (max R (1/s)) (by positivity)
  have cap : ρ ≤ s := by
    have h := (mul_le_mul_of_nonneg_left (le_max_right R (1/s)) hρ.le).trans hsmall.le
    rw [← mul_div_assoc,mul_one,div_le_one hs] at h
    exact h
  refine ⟨ρ,hρ,hr,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le)
    hsmall,?_⟩
  filter_upwards [cuts] with n hn
  obtain ⟨c,hm,hP,hU,hc,stage⟩ := hn
  refine ⟨c,hm,hP,hU,hc,?_⟩
  have bound (i) := (hw i).2
  obtain ⟨b,hb',bridge⟩ := choose_bridge o hC hβ hξ bound c hρ hr l H J σ (min ε 1)
  intro η₀ h₀
  obtain ⟨η,hη,hη₀,hηβ,last⟩ := stage (min b η₀) (lt_min hb' h₀)
  obtain ⟨hηb,hit⟩ := lt_min_iff.mp hη₀
  refine ⟨η,hη,hit,hηβ,?_⟩
  filter_upwards [last,eventually_gt_atTop (N+1+maxOrder (coupling H β σ) H)] with d hd hn'
  refine ⟨by unfold amp;positivity,hn',?_⟩
  intro start hstart
  obtain ⟨P⟩ := hd start
  refine ⟨P,bridge η hη hηb d start P,?_⟩
  let t := (c.basis hρ).step d
  have p : Near o s d t := ⟨c,hP,hU,hc,P.data.larger,ρ,hρ,cap,Or.inl rfl⟩
  have q : Near o s d (flip d t) := ⟨c,hP,hU,hc,P.data.larger,ρ,hρ,cap,Or.inr rfl⟩
  have h1 : ‖t‖ ≤ M := by simpa using hp d t p 1
  have hflip : ‖flip d t‖ ≤ M := by simpa using hp d _ q 1
  have small : min τ (1/(l:ℝ))*M ≤ ξ/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le).trans_eq (div_mul_cancel₀ _ hM.ne')
  refine second_estimate P (min_le_right _ _) hC hβ hb hr diag bound he hH hstart hM small h1 ?_
  intro x hx
  refine action_size t (fun j hj => ?_) hx
  refine le_trans ?_ ((row_norm (flip d t) j d).trans hflip)
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by
    rw [flip_atom t i j (Finset.mem_range.mp hi) hj])

end Block
end Krylov
end TQ.Bands
end
