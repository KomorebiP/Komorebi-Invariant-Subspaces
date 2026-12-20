module
public import SymmetricCoordinates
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
open scoped ENNReal ComplexConjugate


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


theorem KBelow.sum {z x : Probe} (h : KBelow z x C) (hx : SumProbe x) : SumProbe z := by
  obtain ⟨a,φ,e⟩ := hx
  obtain ⟨b,ψ,k,_⟩ := h 1 zero_lt_one a φ e 1 zero_lt_one
  exact ⟨b,ψ,k⟩

namespace FullySymmetric
variable (X : FullySymmetric E)

def exactSpace : Exact E where
  read := X.read
  inj := X.read_inj
  sum x := (X.reads x).sum (X.sum x)
  inc := X.inclusion
  core_eq := X.core_read
  mono := by
    intro x z C hc h
    obtain ⟨f,m,hf,hz⟩ := (h.sum ((X.reads x).sum (X.sum x))).function
    obtain ⟨y,e,k⟩ := X.submajor_scaled x m hf hc
      ((kBelow_iff hz (X.reads x) hf (X.sum x) hc).mp h)
    refine ⟨y,?_,k⟩
    apply LinearMap.ext
    intro a
    rw [X.reads y a,hz a]
    exact integral_congr_ae (by filter_upwards [e] with t ht; rw [ht])

def functions : Functions X.exactSpace where
  val := X.val
  meas := X.meas
  finite x := (X.sum x).local_int
  inc a := (X.core_exists a).choose_spec
  test x := X.reads x

end FullySymmetric

namespace Functions
variable {X : Exact E} (d : Functions X)

theorem sum_val (x : E) : InSum (d.val x) := by
  obtain ⟨f,_,hf,h⟩ := (X.sum x).function
  have e : d.val x =ᵐ[half] f := by
    apply integral_unique (d.finite x) hf.local_int
    intro a
    rw [← d.test,h a]
  obtain ⟨a,b,k⟩ := hf
  exact ⟨a,b,e.trans k⟩

def symmetric : FullySymmetric E where
  val := d.val
  meas := d.meas
  inj _ _ e := d.unique e
  add := d.add_val
  smul := d.smul_val
  sum := d.sum_val
  contains := by
    intro a h
    let b := h.toLp _
    let v : Core := ⟨(a,infinityDual b),(common_iff a b).mpr h.coeFn_toLp.symm⟩
    exact ⟨X.inc v,d.inc v⟩
  submajor := by
    intro x f _ hf h
    obtain ⟨z,hz⟩ := hf.probe
    have e : KBelow z (X.read x) 1 :=
      (kBelow_iff hz (show Reads (X.read x) (d.val x) from d.test x)
        hf (d.sum_val x) zero_le_one).mpr (by simpa using h)
    obtain ⟨y,hy,b⟩ := X.mono x z 1 zero_le_one e
    refine ⟨y,integral_unique (d.finite y) hf.local_int ?_,by simpa using b⟩
    intro a
    rw [← d.test,hy,hz a]

end Functions
end Budget.Cells

end Block
end Krylov
end TQ.Bands
end
