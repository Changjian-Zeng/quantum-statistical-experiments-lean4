import QuantumCommon.MeanBasic

/-! The trace of the matrix path recovers the operational profile. -/
namespace QuantumCommon
open QCert Matrix Real
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B V M : Sq I} {a b : I → ℝ} {s t : ℝ}

theorem hasMean_exists (ha : A.PosSemidef) (hb : B.PosSemidef) (s : ℝ) :
    ∃ M, HasMean A B s M := by
  obtain ⟨V,a,b,hv,hu,hw,e,f⟩ := exists_psd_pair ha hb
  exact ⟨_,V,a,b,hv,hu,hw,e,f,rfl⟩

theorem pairField_psd (V : Sq I) (ha : ∀ i, 0 ≤ a i) :
    (pairField V a).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨ha i,rfl⟩

theorem operatorPath_psd (V : Sq I) (a b : I → ℝ) (s : ℝ) :
    (operatorPath V a b s).PosSemidef := by
  apply pairField_psd
  intro i
  dsimp [edgeSeg]
  split
  · exact mul_nonneg (by grind) (exp_pos _).le
  · exact le_rfl

theorem hasMean_trace (h : HasMean A B s M) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    M.trace.re = commonProfile A B s := by
  obtain ⟨V,a,b,hv,ha,hb,e,f,rfl⟩ := h
  rw [profile_eq hv ha hb e f hs,operatorPath,pairField,trace_congruence,pressure]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < a i ∧ 0 < b i
  · simp [sharedWeight,sharedRatio,edgeSeg,hi,colMass,mul_assoc]
  · simp [sharedWeight,sharedRatio,edgeSeg,hi]

end QuantumCommon
