import QuantumCommon.Weight
import Mathlib.Data.Int.Interval

/-! A positive two-sided exponentially bounded profile has a rightmost
maximizer. No nonnegativity assumption at the other sites is needed. -/
namespace QuantumCommon
open Finset

theorem edge_rightmost (g : ℤ → ℝ) (hp : 0 < g 0)
    (hb : ∀ j : ℤ, g j ≤ min ((2:ℝ)^j) ((2:ℝ)^(-j))) :
    ∃ J : ℤ, (∀ j, g j ≤ g J) ∧ ∀ j, J < j → g j < g J := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((g 0)⁻¹) (show (1:ℝ) < 2 by norm_num)
  have ht : (2:ℝ)^(-(N:ℤ)) < g 0 := by
    rw [zpow_neg,zpow_natCast]
    exact (inv_lt_comm₀ (by positivity) hp).mpr hN
  let S := Icc (-(N:ℤ)) (N:ℤ)
  have hzero : (0:ℤ) ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
  have hout (j : ℤ) (hj : j ∉ S) : g j < g 0 := by
    have h : ¬ (-(N:ℤ) ≤ j ∧ j ≤ N) := fun e => hj (mem_Icc.mpr e)
    apply lt_of_le_of_lt (hb j)
    apply lt_of_le_of_lt _ ht
    rcases le_total j (-(N:ℤ)) with hj' | hj'
    · exact min_le_of_left_le (zpow_le_zpow_right₀ (by norm_num) hj')
    · exact min_le_of_right_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨i,hi,hmax⟩ := exists_max_image S g ⟨0,hzero⟩
  let R := S.filter (fun j => g j = g i)
  have hr : R.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨J,hJ,hj⟩ := exists_max_image R id hr
  have he : g J = g i := (mem_filter.mp hJ).2
  have hall (j : ℤ) : g j ≤ g J := by
    rw [he]
    by_cases h : j ∈ S
    · exact hmax j h
    · exact (hout j h).le.trans (hmax _ hzero)
  refine ⟨J,hall,fun j h => (hall j).lt_of_ne ?_⟩
  intro eq
  by_cases hs : j ∈ S
  · exact h.not_ge (hj j (mem_filter.mpr ⟨hs,eq.trans he⟩))
  · exact (hout j hs).not_ge ((hall 0).trans_eq eq.symm)

end QuantumCommon
