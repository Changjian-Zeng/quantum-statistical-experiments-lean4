import QuantumCommon.AdaptiveProject
import QuantumCommon.AdaptiveEnds
import QuantumCommon.PrefixOrtho

/-! A downward closed set of small total overlap admits simultaneous corrections. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

theorem adaptive_flag (x y : Fin d → F → ℂ) (W : Fin d → Fin d → Prop) [DecidableRel W]
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∑ k, vecProj (y k) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hw : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hm : (∑ i, ∑ j, if W i j then overlapSquares x y i j else 0) ≤ 1/2048) :
    ∃ a : Fin d → F → ℂ, (∀ l i, l < i → star (x l) ⬝ᵥ a i = 0) ∧
      (∀ i j, W i j → star (a i) ⬝ᵥ y j = 0) ∧
      (∀ i, ∑ t, ‖a i t‖ ^ 2 ≤ 1) ∧
      (∑ i, ∑ t, ‖a i t - x i t‖ ^ 2) ≤ (1/32 : ℝ)^2 := by
  let m (i : Fin d) := ∑ j, if W i j then overlapSquares x y i j else 0
  have hn (i : Fin d) : 0 ≤ m i := by
    refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hrow (i : Fin d) : ∃ a : F → ℂ, (∀ l, l < i → star (x l) ⬝ᵥ a = 0) ∧
      (∀ j, W i j → star a ⬝ᵥ y j = 0) ∧
      (∑ t, ‖a t‖ ^ 2) ≤ 1 ∧ (∑ t, ‖a t - x i t‖ ^ 2) ≤ 2 * m i := by
    let s := Finset.univ.filter (W i)
    let P := ∑ l ∈ Finset.Iio i, vecProj (x l)
    let Q := ∑ j ∈ s, vecProj (y j)
    obtain ⟨hp,hi,hf,hz⟩ := prefix_orthogonal_sum x hx nx (Finset.Iio i)
    obtain ⟨hq,hj,hg,_⟩ := prefix_orthogonal_sum y hy ny s
    have hv (l) : (vecProj (x l) * Q).trace.re =
        ∑ j ∈ s, overlapSquares x y l j := by
      rw [trace_mul_comm, prefix_eval]
      unfold Q
      simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_vecProj_mulVec,
        Complex.re_sum, Complex.ofReal_re, overlapSquares]
    have hl : (P * Q).trace.re ≤ 1/4 := by
      unfold P
      rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
      refine le_trans (b := ∑ l, m l) ?_ (hm.trans (by norm_num))
      refine le_trans (b := ∑ l ∈ Finset.Iio i, m l) (Finset.sum_le_sum ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hn l)
      intro l hl
      rw [hv]
      unfold m
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro j hj'
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hj'
      exact Finset.mem_filter.mpr ⟨ha,hw l j i j (Finset.mem_Iio.mp hl).le le_rfl hb⟩
    have hi' : (vecProj (x i) * Q).trace.re = m i := by
      rw [hv]
      exact Finset.sum_filter _ _
    obtain ⟨a,ha,hb,hc,hd⟩ := adaptive_project hp hi hq hj (x i) (nx i) (hz i (by simp)) hl
    rw [hi'] at hd
    exact ⟨a, fun l h => ha _ (hf l (Finset.mem_Iio.mpr h)),
      fun j h => hb _ (hg j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)), hc, hd⟩
  choose a ha hb hc hd using hrow
  refine ⟨a, fun l i => ha i l, hb, hc, ?_⟩
  refine le_trans (Finset.sum_le_sum (fun i _ => hd i)) ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)

end QuantumCommon
