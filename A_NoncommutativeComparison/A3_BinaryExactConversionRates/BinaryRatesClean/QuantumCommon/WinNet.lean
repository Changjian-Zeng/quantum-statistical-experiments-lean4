import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


def WinLabel (q : ℚ) : Prop := -1 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ (q:ℝ) ≠ 0

theorem winNet_point {s d : ℝ} (hs : s ∈ Set.Icc (-1:ℝ) 1) (hd : 0 < d) :
    ∃ q : ℚ, WinLabel q ∧ |s - (q:ℝ)| < d := by
  by_cases h : s ≤ 0
  · by_cases he : s = 0
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 0 < min d 1 from lt_min hd one_pos)
      rw [lt_min_iff] at hq'
      refine ⟨q,⟨by linarith,hq'.2,hq.ne'⟩,abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show s < min (s+d) 0 from
      lt_min (by linarith) (lt_of_le_of_ne h he))
    rw [lt_min_iff] at hq'
    exact ⟨q,⟨hs.1.trans_lt hq,by linarith,hq'.2.ne⟩,abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show max (s-d) 0 < s from
      max_lt (by linarith) (lt_of_not_ge h))
    rw [max_lt_iff] at hq
    exact ⟨q,⟨by linarith,hq'.trans_le hs.2,hq.2.ne'⟩,abs_sub_lt_iff.mpr ⟨by linarith,by linarith⟩⟩

theorem winNet {d : ℝ} (hd : 0 < d) :
    ∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q) ∧
      ∀ s ∈ Set.Icc (-1:ℝ) 1, ∃ q ∈ T, |s - (q:ℝ)| < d := by
  let U := fun q : {q : ℚ // WinLabel q} => Metric.ball (q.val:ℝ) d
  have hc : Set.Icc (-1:ℝ) 1 ⊆ ⋃ q, U q := by
    intro s hs
    obtain ⟨q,hq,h⟩ := winNet_point hs hd
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,Metric.mem_ball.mpr (by rwa [Real.dist_eq])⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hc
  refine ⟨T.image Subtype.val,?_,fun s hs => ?_⟩
  · intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    exact a.property
  · obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hT hs)
    obtain ⟨h₁,h₂⟩ := Set.mem_iUnion.mp hq
    exact ⟨_, Finset.mem_image_of_mem Subtype.val h₁, by
      rw [← Real.dist_eq]; exact Metric.mem_ball.mp h₂⟩

end QuantumCommon
