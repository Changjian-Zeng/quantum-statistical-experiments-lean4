import ChCountIndex

namespace ChebyshevSelector
open Polynomial Finset Real

variable {D V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
  {K : ℕ} {b r η : ℝ}

theorem count_test_le_one {A : V} (h : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) :
    A ≤ 1 := by
  have he := IsSelfAdjoint.le_algebraMap_norm_self A h
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he.trans ((smul_le_smul_of_nonneg_right hn zero_le_one).trans_eq (one_smul ℝ _))

theorem count_test_bounds {A : V} (h : IsSelfAdjoint A) (ha : ‖A‖ ≤ exp b)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    let X := η • (exp b)⁻¹ • A
    0 ≤ 1 + X ∧ 0 ≤ 1 - X ∧ ‖X‖ ≤ η := by
  let X := η • (exp b)⁻¹ • A
  have hs : IsSelfAdjoint X :=
    IsSelfAdjoint.smul (show IsSelfAdjoint η from by simp [IsSelfAdjoint])
      (IsSelfAdjoint.smul (show IsSelfAdjoint (exp b)⁻¹ from by simp [IsSelfAdjoint]) h)
  have hn : ‖X‖ ≤ η := by
    rw [show X = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη (count_test_norm ha)
  refine ⟨?_,sub_nonneg.mpr (count_test_le_one hs (hn.trans hη')),hn⟩
  have hp := sub_nonneg.mpr (count_test_le_one hs.neg (by rw [norm_neg]; exact hn.trans hη'))
  rw [sub_neg_eq_add] at hp
  exact hp

theorem count_index_effect (s : Finset D) (A : D → V) (h : ∀ i ∈ s, IsSelfAdjoint (A i))
    (ha : ∀ i ∈ s, ‖A i‖ ≤ exp b) (hr : 0 ≤ r) (K : ℕ) (i : CountIndex s) :
    let η := exp (-r * K / 8)
    0 ≤ CountEffect s b η (1:V) A i ∧ ‖CountEffect s b η (1:V) A i - 1‖ ≤ η := by
  let η := exp (-r * K / 8)
  have hη : η ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Nat.cast_nonneg K)) (by norm_num))
  rcases i with _ | ⟨i,_|_⟩
  · exact ⟨zero_le_one,by simp; positivity⟩
  · obtain ⟨_,hn,hb⟩ := count_test_bounds (h i i.property) (ha i i.property) (exp_pos _).le hη
    refine ⟨hn,?_⟩
    change ‖1 - η • (exp b)⁻¹ • A i - 1‖ ≤ η
    rwa [sub_right_comm,sub_self,zero_sub,norm_neg]
  obtain ⟨hp,_,hb⟩ := count_test_bounds (h i i.property) (ha i i.property) (exp_pos _).le hη
  refine ⟨hp,?_⟩
  change ‖1 + η • (exp b)⁻¹ • A i - 1‖ ≤ η
  rwa [add_sub_cancel_left]

end ChebyshevSelector
