module
public import SchurBounds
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


def asSeq (d : ℕ) (T : Module.End ℂ Blocks) : Module.End ℂ Seq :=
  (flat d).comp (T.comp (chunk d))

def repeated (a : Op Space) : Module.End ℂ Blocks where
  toFun := copiesOf a
  map_add' := by intro x y;funext i;exact map_add a _ _
  map_smul' := by intro z x;funext i;exact map_smul a _ _

def alternating (H : ℕ) (a : Op Space) : Module.End ℂ Blocks where
  toFun := signed H a
  map_add' := by intro x y;funext i;simp [signed,smul_add]
  map_smul' := by intro z x;funext i;simp [signed,smul_comm (signAt H i) z]

theorem asSeq_pow (hd : 0 < d) {T : Module.End ℂ Blocks}
    (h : ∀ x, Supported d x → Supported d (T x)) (n : ℕ) (x : Seq) :
    ((asSeq d T)^n) x = flat d ((T^n) (chunk d x)) := by
  have stable (k : ℕ) : Supported d ((T^k) (chunk d x)) := by
    induction k with
    | zero => rw [pow_zero];exact supported_chunk _ _
    | succ k ih => rw [pow_succ',Module.End.mul_apply];exact h _ ih
  induction n with
  | zero => rw [pow_zero,pow_zero];exact (flat_chunk hd x).symm
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ',Module.End.mul_apply]
    change flat d (T (chunk d (flat d ((T^n) (chunk d x))))) = _
    rw [chunk_flat (stable n)]

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}

theorem stable (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (x : Blocks) (_ : Supported d x) : Supported d (P.S x) := by
  have h := step_inside c hρ P.data.larger.le
  let y := P.change.symm x
  refine action_preserves h (V H σ)
    (x := coupled (c.basis hρ) (amp η ρ d) P.data.data.u d y) ?_
  rw [split_step]
  intro j
  refine inside_add (h (y j)) ?_
  cases j with
  | zero => exact fun _ _ => rfl
  | succ j =>
    intro i hi
    rw [cross,BoundedContinuousFunction.smul_apply,(start_bound c hρ P.data.larger.le).1 i hi,
      smul_zero]

def Strict (T : Module.End ℂ Seq) (ξ : ℝ) := ∃ b < ξ, Balls T b ∧ Schur T b

/-- All three estimates in (4.2) in a single sequence indexing. The
power is taken *after* flattening. Both matrix bounds are strict with
one common bound per operator, independent of the truncation order. -/
theorem estimates (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)
    (h : First P) (k : Second P) (ha : 0 < amp η ρ d) :
    let a := (c.basis hρ).step c.m
    let T := asSeq d P.S
    let g := doubleRow H (chi (c.basis hρ) (negDet Ω o.u) c.m)
    Strict (T - asSeq d (repeated a)) ξ ∧
    Strict ((amp η ρ d : ℂ)⁻¹ • (T^d) - asSeq d (alternating H a)) ξ ∧
    Summable (fun i => ‖coeffs d P.transported i - coeffs d g i‖) ∧
      (∑' i, ‖coeffs d P.transported i - coeffs d g i‖) < ξ := by
  intro a T g
  have hd := c.pos.trans P.data.larger
  obtain ⟨b,hb,first⟩ := h
  obtain ⟨r,hr,second,power⟩ := k
  have b₁ : Balls (T - asSeq d (repeated a)) b := by
    have sm : Small d (fun x => P.S x - copiesOf a x) b := first
    refine transfer hd sm (fun x => ?_)
    rw [map_sub]
    rfl
  have b₂ : Balls ((amp η ρ d : ℂ)⁻¹ • (T^d) - asSeq d (alternating H a)) r := by
    refine transfer hd second (fun x => ?_)
    have ne : (amp η ρ d : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [LinearMap.sub_apply,LinearMap.smul_apply,asSeq_pow hd (stable P),
      power _ (supported_chunk _ _),map_smul,smul_smul,inv_mul_cancel₀ ne,one_smul,map_sub]
    rfl
  exact ⟨⟨b,hb,b₁,b₁.schur⟩,⟨r,hr,b₂,b₂.schur⟩,flat_rows hd P.close⟩

end Block
end Krylov
end TQ.Bands
end
