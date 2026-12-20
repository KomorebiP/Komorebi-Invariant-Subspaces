module
public import RestrictedEntries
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


def Tri (T : Module.End ℂ Blocks) :=
  ∀ (x : Blocks) (i : ℕ), (∀ j ≤ i, x j = 0) → T x i = 0

theorem Tri.mul {T R : Module.End ℂ Blocks} (h : Tri T) (g : Tri R) :
    Tri (T*R) :=
  fun x i e => h (R x) i fun j hj => g x j fun k hk => e k (hk.trans hj)

theorem tri_repeated (t : Op Space) : Tri (repeated t) := by
  intro x i h
  change t (x i) = 0
  rw [h _ le_rfl,map_zero]

theorem tri_matrix (t : Op Space) (A : Square H) (h : ∀ i j, i < j → A i j = 0) :
    Tri (mat t A) := by
  intro x i hx
  change action _ x i = _
  rw [action]
  split
  · apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ i
    · rw [hx _ hk,map_zero]
    · rw [subst_entry,h _ _ (show i < k.val by omega),map_zero,zero_apply]
  · exact hx _ le_rfl

theorem Tri.entry {T : Module.End ℂ Blocks} (h : Tri T) (hd : 0 < d)
    {i j : ℕ} (hij : i/d < j/d) : asSeq d T (spike j) i = 0 := by
  change T (chunk d (atom j)) (i/d) (i%d) = _
  rw [chunk_atom hd,h (slot (j/d) (atom (j%d))) (i/d) (fun k hk => ite_eq_right (by omega : k ≠ j/d))]
  rfl

variable {o : Old Ω} {N start : ℕ} {w : ℕ → ℝ} {c : Cut} {hρ : 0 < ρ}
    (P : Physical o L H σ N w β ε C ξ c ρ hρ η d start)

def conjugator (t : Op Space) (H : ℕ) (σ : ℕ → ℂ) := mat t (basis H σ)
def reverseC (t : Op Space) (H : ℕ) (σ : ℕ → ℂ) := mat t (inv (basis H σ))

theorem tri_first :
    Tri (reverseC ((c.basis hρ).step d) H σ * make P) := by
  change Tri (mat _ (inv (basis H σ)) *
    (mat ((c.basis hρ).step d) (V H σ) * repeated (synth (c.basis hρ) d)))
  rw [← mul_assoc,mat_mul]
  exact (tri_matrix _ _ (lower σ)).mul (tri_repeated _)

theorem tri_last :
    Tri (readBack P * conjugator ((c.basis hρ).step d) H σ) := by
  change Tri (repeated (analyze (c.basis hρ) d) *
    mat ((c.basis hρ).step d) (back H σ d) * mat _ (basis H σ))
  rw [mul_assoc,mat_mul]
  exact (tri_repeated _).mul (tri_matrix _ _ (back_lower σ d))

theorem flat_inverse {t : Op Space} (hd : 0 < d) (ht : ∀ x, Inside d (t x))
    (A B : Square H) (h : A * B = 1) :
    asSeq d (mat t A) * asSeq d (mat t B) = 1 := by
  ext x : 1
  have stable' : ∀ x, Supported d x → Supported d (mat t B x) :=
    fun _ hx => action_preserves ht B hx
  rw [flatten_mul _ _ stable',← Module.End.mul_apply,mat_mul,h,mat_one]
  exact flat_chunk hd x

end Block
end Krylov
end TQ.Bands
end
