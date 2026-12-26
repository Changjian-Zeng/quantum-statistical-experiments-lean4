import RowDistinct
import RowFamilies

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

theorem reading_pos (hx : shared X) (hy : Y ∈ domain X) (hn : ¬ constant Y) :
    ∃ a ∈ readings X Y, 0 < a := by
  unfold constant at hn
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  have h := distinguish hx (mt (hy.1.1 i j) hij)
  refine ⟨_,⟨hy,fun Z => -Real.log (low (pairMask i j) Z),
    .inl ⟨pairMask i j,fun _ _ _ _ => Set.mem_univ _,rfl⟩,h,rfl⟩,?_⟩
  exact div_pos (distinguish hy.2 hij) h

theorem row_positive (hx : shared X) (hy : Y ∈ domain X) : 0 < rowRate X Y := by
  have e := (domain_iff hx).mp hy
  have h := positive_inverse (cone_base _) (dominates (point X)) ⟨point Y,e⟩
  rw [capacity_inverse (cone_base _) (dominates _),← spectrum_eq hx hy] at h
  apply lt_of_lt_of_le _ (rate_le_row hx)
  rwa [testRate,ite_eq_left hy]

theorem row_finite (hx : shared X) (hy : Y ∈ domain X) (hn : ¬ constant Y) :
    rowRate X Y < ∞ := by
  obtain ⟨a,ha,h⟩ := reading_pos hx hy hn
  rw [rowRate,ite_eq_left hy,lt_top_iff_ne_top,ENNReal.inv_ne_top]
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr h)
    (le_sSup (Set.mem_image_of_mem ENNReal.ofReal ha)))

theorem row_constant (hx : shared X) (hy : Y ∈ domain X) (hn : constant Y) :
    rowRate X Y = ∞ := by
  have h := rate_le_row (Y := Y) hx
  rw [equal_output hx hy hn] at h
  exact top_unique h

end RowSpectrum

#print axioms RowSpectrum.reading_pos
#print axioms RowSpectrum.row_positive
#print axioms RowSpectrum.row_finite
#print axioms RowSpectrum.row_constant
