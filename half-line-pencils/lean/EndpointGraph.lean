module
public import CommonDomain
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

namespace Budget.Cells
open MeasureTheory

variable {hΩ : Differentiable ℂ Ω} {req : Requests} {N : ℕ}
    (r : Schedule.Run (stages hΩ) Ω req N)
    (p : ∀ n, Visit n (r.a n).state (r.a (n+1)).state)


/-- The graph of the embedding of the bounded integrable functions into the two
endpoints. Test against bounded integrable functions using the bilinear integral. -/
def Common (x : OneSpace) (φ : Row) : Prop :=
  ∀ (g : ℝ → ℂ) (M : ℝ) (hg : Integrable g volume) (hb : ∀ t, ‖g t‖ ≤ M)
    (y : OneSpace), y =ᵐ[half] g → φ y = functional hg hb x

def Compatible (T R : Op OneSpace) : Prop :=
  ∀ (x : OneSpace) (φ : Row), Common x φ → Common (T x) (φ.comp R)

theorem graph_iff (x : OneSpace) (φ : Row) :
    Common x φ ↔ Represents r p x φ := by
  constructor
  · intro h f
    exact h f.val _ (Dyadic.integrable r p f.property) (dyadic_bound r p f).choose_spec
      (intoOne r p f) (in_one r p f).coeFn_toL1
  · intro h g M hg hb y hy
    exact rep_swap r p h (rep_integral r p hg hb hy)

theorem transpose_stages (n : ℕ) :
    Compatible (direct r p n) (reverseOp r p n) ∧ Compatible (reverseOp r p n) (direct r p n) := by
  constructor
  · intro x φ h
    apply (graph_iff r p _ _).mpr
    intro f
    rw [ContinuousLinearMap.comp_apply,reverseOp,lift_eq _ _ _ _ _ (paired_cut r p n).symm]
    exact ((graph_iff r p x φ).mp h (backwardStep r p n f)).trans
      (DFunLike.congr_fun (transpose_step_rows r p n f).1.symm x)
  · intro x φ h
    apply (graph_iff r p _ _).mpr
    intro f
    rw [ContinuousLinearMap.comp_apply,direct,lift_eq _ _ _ _ _ (paired_cut r p n)]
    exact ((graph_iff r p x φ).mp h (forwardStep r p n f)).trans
      (DFunLike.congr_fun (transpose_step_rows r p n f).2.symm x)


theorem compatible_limit {A B : ℕ → Op OneSpace} {T R : Op OneSpace}
    (ht : Tendsto A atTop (𝓝 T)) (hr : Tendsto B atTop (𝓝 R))
    (h : ∀ n, Compatible (A n) (B n)) : Compatible T R := by
  intro x φ hx g M hg hb y hy
  have hl : Tendsto (fun n => φ (B n y)) atTop (𝓝 (φ (R y))) :=
    φ.continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℂ OneSpace y).continuous.continuousAt.tendsto.comp hr)
  have hd : Tendsto (fun n => functional hg hb (A n x)) atTop (𝓝 (functional hg hb (T x))) :=
    (functional hg hb).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℂ OneSpace x).continuous.continuousAt.tendsto.comp ht)
  exact tendsto_nhds_unique (hl.congr fun n => h n x φ hx g M hg hb y hy) hd

theorem transpose_limits {T R : Op OneSpace} (ht : Tendsto (direct r p) atTop (𝓝 T))
    (hr : Tendsto (reverseOp r p) atTop (𝓝 R)) : Compatible T R ∧ Compatible R T :=
  ⟨compatible_limit ht hr (fun n => (transpose_stages r p n).1),
    compatible_limit hr ht (fun n => (transpose_stages r p n).2)⟩

theorem Compatible.mul {A B T R : Op OneSpace} (h : Compatible T R) (k : Compatible A B) :
    Compatible (T*A) (B*R) := fun x φ hx => h _ _ (k x φ hx)

def core : Submodule ℂ (OneSpace × Row) where
  carrier := {z | Common z.1 z.2}
  zero_mem' := by
    intro g M hg hb y _
    change 0 = functional hg hb 0
    rw [map_zero]
  add_mem' := by
    intro a b ha hb g M hg h y hy
    change a.2 y + b.2 y = functional hg h (a.1+b.1)
    rw [map_add,ha g M hg h y hy,hb g M hg h y hy]
  smul_mem' := by
    intro c a ha g M hg h y hy
    change c • a.2 y = functional hg h (c • a.1)
    rw [map_smul,ha g M hg h y hy]

abbrev Core := ↥core
def vec : Core →ₗ[ℂ] OneSpace := (LinearMap.fst ℂ OneSpace Row).comp core.subtype
def form : Core →ₗ[ℂ] Row := (LinearMap.snd ℂ OneSpace Row).comp core.subtype

theorem common_core (a : Core) : Common (vec a) (form a) := a.property

include p in
theorem core_symm (a b : Core) : form a (vec b) = form b (vec a) :=
  rep_swap r p ((graph_iff r p _ _).mp (common_core a)) ((graph_iff r p _ _).mp (common_core b))

def coreStep (f : spanSteps r p) : Core :=
  ⟨(intoOne r p f,asRow r p f),(graph_iff r p _ _).mpr (rep_step r p f)⟩

end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
