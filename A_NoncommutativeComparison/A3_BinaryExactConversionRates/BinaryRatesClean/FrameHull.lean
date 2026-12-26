import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace NearForms
open MeasureTheory
set_option maxHeartbeats 1200000

def masses (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}

theorem masses_compact (n : ℕ) : IsCompact (masses n) := by
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def bary (s : Set E) (n : ℕ) (p : ↥(masses n) × (Fin n → ↥s)) : E :=
  ∑ i, p.1.val i • (p.2 i).val

theorem compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let d := Module.finrank ℝ E + 1
  have e : convexHull ℝ s = ⋃ n : Fin (d+1), Set.range (bary s n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨I, f, z, w, sub, ind, pos, tot, val⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have dim : Fintype.card I ≤ d :=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin I).symm
      have hw : (fun j => w (e j)) ∈ masses (Fintype.card I) := by
        refine ⟨⟨fun j => (pos _).le, fun j => ?_⟩, (e.sum_comp w).trans tot⟩
        exact (Finset.single_le_sum (f := w) (fun i _ => (pos i).le)
          (Finset.mem_univ (e j))).trans_eq tot
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card I, Nat.lt_succ_of_le dim⟩,
        ⟨⟨_, hw⟩, fun j => ⟨z (e j), sub (Set.mem_range_self _)⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans val
    · intro hx
      obtain ⟨n, p, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (w := p.1.val) (z := fun i => (p.2 i).val)
        (fun i _ => p.1.property.1.1 i) p.1.property.2
        (fun i _ => subset_convexHull ℝ s (p.2 i).property)
  rw [e]
  have : CompactSpace ↥s := isCompact_iff_compactSpace.mp hs
  apply isCompact_iUnion
  intro n
  have : CompactSpace ↥(masses n.val) := isCompact_iff_compactSpace.mp (masses_compact _)
  apply isCompact_range
  unfold bary
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem finite_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] [CompleteSpace E] {s : Set A} {f : A → E}
    (hs : IsCompact (f '' s)) (ae : ∀ᵐ x ∂μ, x ∈ s) (fi : Integrable f μ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (x : J → A), (∀ i, 0 < w i) ∧
      (∀ i, x i ∈ s) ∧ (∑ i, w i • f (x i)) = (∫ z, f z ∂μ) ∧ (∑ i, w i) = 1 := by
  have mem : (∫ z, f z ∂μ) ∈ convexHull ℝ (f '' s) :=
    (convex_convexHull ℝ _).integral_mem (compact_hull hs).isClosed
      (ae.mono fun z hz => subset_convexHull ℝ _ ⟨z, hz, rfl⟩) fi
  obtain ⟨I, t, z, w, sub, _, pos, tot, val⟩ := eq_pos_convex_span_of_mem_convexHull mem
  have lift : ∀ i, ∃ a ∈ s, f a = z i := fun i => sub (Set.mem_range_self i)
  choose x hx he using lift
  exact ⟨I, t, w, x, pos, hx, by simpa only [he] using val, tot⟩

end NearForms
#print axioms NearForms.masses
#print axioms NearForms.masses_compact
#print axioms NearForms.bary
#print axioms NearForms.compact_hull
#print axioms NearForms.finite_integral
