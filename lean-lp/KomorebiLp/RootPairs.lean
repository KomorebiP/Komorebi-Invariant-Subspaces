import KomorebiLp.SmallFactors
import Mathlib.Data.Multiset.Basic

/-! Partitioning an invariant multiset into fixed points and conjugate pairs. -/

namespace KomorebiLp.RootPairs

inductive OrbitBlock {α : Type*} (f : α → α) where
  | fixed (a : α) (ha : f a = a)
  | pair (a : α) (ha : f a ≠ a)

def members {α : Type*} {f : α → α} : OrbitBlock f → Multiset α
  | .fixed a _ => {a}
  | .pair a _ => a ::ₘ f a ::ₘ 0

def collect {α : Type*} {f : α → α} : List (OrbitBlock f) → Multiset α
  | [] => 0
  | b :: B => members b + collect B

theorem partition {α : Type*} {f : α → α} (hf : Function.Involutive f)
    (s : Multiset α) (hs : s.map f = s) :
    ∃ bs : List (OrbitBlock f), collect bs = s := by
  classical
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases h0 : s = 0
    · exact ⟨[], h0.symm⟩
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    let u := s.erase a
    have hu : a ::ₘ u = s := Multiset.cons_erase ha
    have hult : u < s := Multiset.erase_lt.mpr ha
    by_cases hfix : f a = a
    · have he : a ::ₘ u.map f = a ::ₘ u := by
        have he' : (a ::ₘ u).map f = a ::ₘ u := by simpa only [hu] using hs
        simpa only [Multiset.map_cons, hfix] using he'
      obtain ⟨bs, hbs⟩ := ih u hult ((Multiset.cons_inj_right a).mp he)
      exact ⟨.fixed a hfix :: bs, by simp [collect, members, hbs, hu]⟩
    · have hmf : f a ∈ s := hs ▸ Multiset.mem_map.mpr ⟨a, ha, rfl⟩
      have hmu : f a ∈ u := (Multiset.mem_erase_of_ne hfix).mpr hmf
      let v := u.erase (f a)
      have hv : f a ::ₘ v = u := Multiset.cons_erase hmu
      have hvlt : v < s := (Multiset.erase_lt.mpr hmu).trans hult
      have he : a ::ₘ f a ::ₘ v = s := by rw [hv, hu]
      have he' : (a ::ₘ f a ::ₘ v).map f = a ::ₘ f a ::ₘ v := by
        simpa only [he] using hs
      have he'' : a ::ₘ f a ::ₘ v.map f = a ::ₘ f a ::ₘ v := by
        rw [Multiset.cons_swap a (f a)]
        simpa only [Multiset.map_cons, hf a] using he'
      obtain ⟨bs, hbs⟩ := ih v hvlt
        ((Multiset.cons_inj_right (f a)).mp ((Multiset.cons_inj_right a).mp he''))
      exact ⟨.pair a hfix :: bs, by simp [collect, members, hbs, he]⟩

theorem root_blocks {r : ℝ} (hr : 0 ≤ r) (F : SmallFactors.SmallFactor r) :
    ∃ bs : List (OrbitBlock (starRingEnd ℂ : ℂ →+* ℂ)),
      collect bs = F.rootPoly.roots ∧
      ∀ b ∈ bs, ∀ z ∈ members b, ‖z‖ ≤ r := by
  obtain ⟨bs, hbs⟩ := partition
    (f := (starRingEnd ℂ : ℂ →+* ℂ)) star_star _ (SmallFactors.rootPoly_conj F)
  refine ⟨bs, hbs, fun b hb z hz => SmallFactors.root_bound hr F ?_⟩
  rw [← hbs]
  clear hbs
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Multiset.mem_add.mpr (Or.inl hz)
    · exact Multiset.mem_add.mpr (Or.inr (ih hb))

end KomorebiLp.RootPairs
