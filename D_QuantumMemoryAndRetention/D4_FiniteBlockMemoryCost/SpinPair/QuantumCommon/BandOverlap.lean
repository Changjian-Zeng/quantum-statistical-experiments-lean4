import QuantumCommon.BandRadius

noncomputable section
namespace QuantumCommon
open Real

def bandOverlap {N : ℕ} (F : Fin N → ℝ) (J γ W : ℝ) : Prop :=
  (∀ i, F i ≤ J) ∧ ∀ i j, 0 < F i → 0 < F j →
    (i.val:ℝ)-j.val ≤ bandRad J γ W (F i) + bandRad J γ W (F j)

theorem band_overlap_iff {N : ℕ} {F : Fin N → ℝ} {J γ W : ℝ}
    (hJ : 0 < J) (hγ : 0 < γ) (hW : W ≠ 0) :
    (∃ r, ∀ i, F i ≤ J * sourceGaussian γ W r i) ↔ bandOverlap F J γ W := by
  classical
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨fun i => (hr i).trans (mul_le_of_le_one_right hJ.le
      (source_gaussian_mem _ _ _ hγ.le).2),?_⟩
    intro i j hi hj
    have hi' := (abs_le.mp ((band_radius_iff hJ hγ hW hi).mp (hr i)).2).2
    have hj' := (abs_le.mp ((band_radius_iff hJ hγ hW hj).mp (hr j)).2).1
    linarith only [hi',hj']
  · rintro ⟨hvalue,hpair⟩
    let S := Finset.univ.filter (fun i => 0 < F i)
    by_cases hS : S.Nonempty
    · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S
        (fun j => (j.val:ℝ)-bandRad J γ W (F j)) hS
      refine ⟨(j.val:ℝ)-bandRad J γ W (F j),?_⟩
      intro i
      by_cases hi : 0 < F i
      · have h₁ := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
        have h₂ := hpair j i (Finset.mem_filter.mp hj).2 hi
        exact (band_radius_iff hJ hγ hW hi).mpr ⟨hvalue i,
          abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩⟩
      · exact (le_of_not_gt hi).trans (mul_nonneg hJ.le (Real.exp_pos _).le)
    · refine ⟨0,fun i => le_trans ?_ (mul_nonneg hJ.le (Real.exp_pos _).le)⟩
      exact le_of_not_gt fun hi => hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem band_center_iff_overlap {m : ℕ} {p q x y t v g J γ W : ℝ}
    (hJ : 0 < J) (hγ : 0 < γ) (hW : W ≠ 0) :
    (∃ r, ∀ b, bandAtCenter m p q x y t v g J γ W b r) ↔
    bandOverlap (bandTipValue m p q x y t v g) J γ W := by
  rw [← band_overlap_iff hJ hγ hW]
  exact exists_congr fun _ => forall_congr' fun _ =>
    band_tip_iff_value (mul_nonneg hJ.le (Real.exp_pos _).le)

end QuantumCommon
