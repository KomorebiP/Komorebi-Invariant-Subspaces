module
public import SignedOperators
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


namespace Budget

local instance : NormOneClass (Op Space) where
  norm_one := by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [one_mul];exact le_rfl)
    · have h := ((1 : Op Space).le_opNorm (atom 0)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Cut.atom_bound _))
      have e := (atom 0).norm_coe_le_norm 0
      change ‖spike 0 0‖ ≤ ‖atom 0‖ at e
      simp only [spike,ite_true,norm_one] at e
      exact e.trans h

variable {s y : State Ω} {n : ℕ} (v : Visit n s y)
namespace Visit

theorem old_bound : ‖v.old‖ ≤ v.selection.M := (repeat_norm _ _).trans v.bound

theorem control :
    Splitting.Control (v.selection.M+1) v.selection.ξ (operator y.o) v.old := by
  have hξ := v.selection.poly.1
  have hm := v.selection.pos
  have hs := v.first
  have ha := v.old_bound
  have h₁ := v.selection.poly.2.2.1
  exact ⟨by linarith [norm_sub_norm_le (operator y.o) v.old],by linarith,
    by linarith [mul_nonneg hm.le hξ.le]⟩

theorem transport {p : ℂ[X]} (hp : p ∈ s.family) :
    ‖aeval (operator y.o) p - aeval v.old p‖ < θ s n :=
  (v.control.poly v.selection.poly.1.le p).gap.trans_lt
    (v.selection.poly.2.2.2.1 p hp)

theorem split {p q : ℂ[X]} (hp : p ∈ s.family) (hq : q ∈ s.family) :
    ‖aeval (operator y.o) (Splitting.test (root p) (root q) v.link.d v.scale) -
      (project v.link.d 0 * aeval v.old p + project v.link.d v.link.H * aeval v.old q)‖ <
        θ s n := by
  have h := Splitting.split (root p) (root q) (positive_charge n s.pos)
    (operator y.o) v.old (project v.link.d 0) (project v.link.d v.link.H)
    (repeat_commute _ _ _) (repeat_commute _ _ _)
    (by rw [project_mul,ite_eq_left rfl]) (by rw [project_mul,ite_eq_left rfl])
    (by rw [project_mul,ite_eq_right v.height.ne]) (by rw [project_mul,ite_eq_right v.height.ne'])
    v.link.d v.scale v.old_bound
    ((signed_norm v.height v.a v.link.d).trans v.bound) v.selection.poly.1
    v.selection.poly.2.2.1 (v.selection.poly.2.2.2.2 p hp q hq)
    v.first.le v.second.le
  rw [times_root (s.dvd p hp),times_root (s.dvd q hq)] at h
  exact h

include v in
theorem growth : ‖operator y.o‖ ≤ ‖operator s.o‖ + θ s n := by
  have h := v.compare 1
  rw [pow_one,pow_one] at h
  exact (norm_le_norm_sub_add (operator y.o) v.old).trans
    ((add_le_add (v.first.trans v.selection.poly.2.1).le h).trans_eq (add_comm _ _))

end Visit

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)

theorem power_step {i n : ℕ} (h : i ≤ n) :
    let k := (p i).selection.k
    ‖operator (r.a (n+1)).state.o ^ k‖ ≤ ‖operator (r.a n).state.o ^ k‖ +
      (1/2:ℝ)^(n-i+2) * rate i ^ k := by
  intro k
  have e := ((p n).control.pow (p n).selection.poly.1.le k).gap.trans_lt (power_charge r p h)
  exact (norm_le_norm_sub_add _ ((p n).old^k)).trans
    ((add_le_add e.le ((p n).compare k)).trans_eq (add_comm _ _))

include p in
/-- The sparse power condition in Schedule.Cuts for the uncompressed
models on bounded sequences. -/
theorem sparse_steps (i : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ‖operator (r.a i).state.o ^ k‖ ≤ ((1/2:ℝ)^i)^k / 2 ∧
      ∀ n ≥ i, ‖operator (r.a (n+1)).state.o ^ k‖ ≤ ‖operator (r.a n).state.o ^ k‖ +
        (1/2:ℝ)^(n-i+2) * ((1/2:ℝ)^i)^k :=
  ⟨(p i).selection.k,(p i).selection.one,(p i).selection.small_power,
    fun _ h => power_step r p h⟩

end Budget

end Block
end Krylov
end TQ.Bands
end
