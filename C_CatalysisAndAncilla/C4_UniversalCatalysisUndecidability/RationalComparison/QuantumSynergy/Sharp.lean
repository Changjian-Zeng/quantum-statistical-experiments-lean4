import QuantumSynergy.ColorTables
import QuantumSynergy.WalkInvariant
import QuantumSynergy.FamilyRealization
import QuantumSynergy.Downsets

namespace QuantumSynergy
open MultiHypCatalysis

variable {h m L r : ℕ}

def Separated (x : Fin m → Fin L → Fin h) : Prop :=
  ∀ i j, i ≠ j → ∃ miss : Fin L → Fin L → Fin h,
    (∀ p q, x i p = x j q → x i p ≠ miss p q) ∧
    (∀ p q u v, x i p = x j q → x i u = x j v →
      p.val ≤ u.val + 1 → u.val ≤ p.val + 1 → q.val ≤ v.val + 1 → v.val ≤ q.val + 1 →
      miss p q = miss u v)

theorem paths_apart (hh : 3 ≤ h) (x : Fin m → Fin L → Fin h)
    (onto : ∀ i a, ∃ p, x i p = a) (sep : Separated x) :
    ∀ i j, i ≠ j → ∀ w, IsSpanningWord w →
      matWordProd (pathColorExp (x i)) w ≠ 0 →
      matWordProd (pathColorExp (x j)) w ≠ 0 → False := by
  intro i j ne w hw
  obtain ⟨miss,a,s⟩ := sep i j ne
  have nw : w ≠ [] := by
    rintro rfl
    exact List.not_mem_nil (hw ⟨0, by omega⟩)
  exact walk_exclusion _ _ miss a s (onto i) (onto j) w hw nw

theorem paths_realize (hh : 3 ≤ h) (hm : 0 < m) (x : Fin m → Fin L → Fin h)
    (onto : ∀ i a, ∃ p, x i p = a) (sep : Separated x) (U : Family r)
    (hl : LowerFamily U) (size : (facets U).card ≤ m) : Realized h U := by
  obtain ⟨F, spec⟩ := enumerate_facets U hl size
  obtain ⟨d,K,hK,real⟩ := realize_facets hh hm (fun i => pathColorExp (x i))
    (fun i => isValidExperiment_pathColorExp _ (onto i))
    (fun i => path_witness _ (onto i) (by omega)) (paths_apart hh x onto sep) F
  exact ⟨d,K,hK,fun D => (real D).trans (spec D).symm⟩

theorem three_family (U : Family r) :
    Realized 3 U ↔ LowerFamily U ∧ (facets U).card ≤ 3 := by
  refine ⟨fun hU => ⟨realized_lower U hU, ?_⟩, fun hU =>
    paths_realize (by decide) (by decide) threeColor three_onto three_cert U hU.1 hU.2⟩
  obtain ⟨d,K,hK,spec⟩ := hU
  rw [word_facets K U spec]
  exact (h3_maximal_spanning_subsets_card_le_three K (fun i => (hK i).2.1)).1

theorem four_family (U : Family r) :
    Realized 4 U ↔ LowerFamily U ∧ (facets U).card ≤ 24 := by
  refine ⟨fun hU => ⟨realized_lower U hU, ?_⟩, fun hU =>
    paths_realize (by decide) (by decide) fourColor four_onto four_cert U hU.1 hU.2⟩
  obtain ⟨d,K,hK,spec⟩ := hU
  rw [word_facets K U spec]
  exact (h4_maximal_spanning_subsets_card_le_twentyfour K (fun i => (hK i).2.1)).1

theorem classification (U : Family r) :
    (Realized 2 U ↔ U = Finset.univ) ∧
    (Realized 3 U ↔ LowerFamily U ∧ (facets U).card ≤ 3) ∧
    (Realized 4 U ↔ LowerFamily U ∧ (facets U).card ≤ 24) ∧
    (∀ k, 5 ≤ k → (Realized k U ↔ LowerFamily U)) :=
  ⟨two_family U, three_family U, four_family U, fun _ hk => many_family hk U⟩

end QuantumSynergy
