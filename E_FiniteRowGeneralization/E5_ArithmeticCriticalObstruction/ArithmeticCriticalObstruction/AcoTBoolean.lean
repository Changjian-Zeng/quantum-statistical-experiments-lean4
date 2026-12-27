import AcoTDensity

namespace ArithmeticCriticalObstruction
open Set Filter Topology

variable {X : Type} [TopologicalSpace X]

theorem dense_away_open {s : Set X} (h : IsOpen s) : Dense (frontier s)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_cases he : (U ∩ s).Nonempty
  · obtain ⟨y,hy,hy'⟩ := he
    exact ⟨y,hy,fun hf => hf.2 (h.interior_eq.symm ▸ hy')⟩
  exact ⟨x,hx,fun hf => he ((mem_closure_iff.mp hf.1) _ hU hx)⟩

def boundaryAlgebra (X : Type) [TopologicalSpace X] : BooleanSubalgebra (Set X) where
  carrier := {s | Dense (frontier s)ᶜ}
  bot_mem' := by
    change Dense (frontier (∅ : Set X))ᶜ
    exact dense_away_open isOpen_empty
  compl_mem' := by
    intro s hs
    change Dense (frontier sᶜ)ᶜ
    rwa [frontier_compl]
  supClosed' := by
    intro s hs t ht
    change Dense (frontier s)ᶜ at hs
    change Dense (frontier t)ᶜ at ht
    refine Dense.mono ?_ (hs.inter_of_isOpen_right ht isClosed_frontier.isOpen_compl)
    intro x hx he
    rcases frontier_union_subset s t he with h|h
    · exact hx.1 h.1
    exact hx.2 h.2
  infClosed' := by
    intro s hs t ht
    change Dense (frontier s)ᶜ at hs
    change Dense (frontier t)ᶜ at ht
    refine Dense.mono ?_ (hs.inter_of_isOpen_right ht isClosed_frontier.isOpen_compl)
    intro x hx he
    rcases frontier_inter_subset s t he with h|h
    · exact hx.1 h.1
    exact hx.2 h.2

def finiteTests (X : Type) [TopologicalSpace X] : BooleanSubalgebra (Set X) :=
  BooleanSubalgebra.closure {s | IsOpen s ∨ IsClosed s}

theorem finite_tests_bound : finiteTests X ≤ boundaryAlgebra X := by
  apply BooleanSubalgebra.closure_le.mpr
  intro s hs
  change Dense (frontier s)ᶜ
  rcases hs with h|h
  · exact dense_away_open h
  rw [← frontier_compl]
  exact dense_away_open h.isOpen_compl

theorem no_finite_tests : Yes ∉ finiteTests RatRegion := by
  intro h
  have hd : Dense (frontier Yes)ᶜ := finite_tests_bound h
  let _ : Nonempty RatRegion := ⟨⟨_,region_exists⟩⟩
  rw [rational_boundary,compl_univ] at hd
  exact Set.not_nonempty_empty hd.nonempty

theorem no_finite_extension {A : Set Omega} (h : ∀ z : Omega, RatPoint z.val →
    (z ∈ A ↔ Accept z.val)) : A ∉ finiteTests Omega := by
  intro hf
  have hd : Dense (frontier A)ᶜ := finite_tests_bound hf
  let _ : Nonempty Omega := ⟨⟨_,omega_exists⟩⟩
  rw [real_boundary h,compl_univ] at hd
  exact Set.not_nonempty_empty hd.nonempty

end ArithmeticCriticalObstruction

