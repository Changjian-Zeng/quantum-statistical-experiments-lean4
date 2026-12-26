import QuantumCommon.SingularPairReal
import QuantumCommon.CrossTarget

/-! All finite block sizes including the empty tensor. Applying the
ordinary comparison theorem to the identity supplies the shared atom. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker
variable {I κ : Type} [Fintype I] [Fintype κ] [DecidableEq I] [DecidableEq κ]
  {A B : Sq I} {K L : Sq κ} {n m : ℕ} {x y : ℝ}

theorem real_block_lower (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : fixedBlocks (crossPair x y) (binaryRows A B) (binaryRows K L) n m) (s t : ℝ) :
    edgeSeg (x^n) (y^n) s * realMass K L s t ≤
      realMass (tensorPowerMat A m ⊗ₖ K) (tensorPowerMat B m ⊗ₖ L) s (t - Real.log (x^n / y^n)) := by
  have hu : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hv : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  obtain ⟨W,hw,ha,hb⟩ := (cross_to_target hu hv (crossLeft_state hu) (crossRight_state hv) n n).mp
    (exact_id (fun i => tensorPowerMat (crossPair x y i) n))
  have he : Exact
      (binaryRows (tensorPowerMat (crossLeft x) n ⊗ₖ K) (tensorPowerMat (crossRight y) n ⊗ₖ L))
      (binaryRows (tensorPowerMat A m ⊗ₖ K) (tensorPowerMat B m ⊗ₖ L)) := by
    obtain ⟨Φ,hΦ⟩ := h
    refine ⟨Φ, fun i => ?_⟩
    fin_cases i
    · exact hΦ 0
    · exact hΦ 1
  exact real_lower hk hl (exact_positive he) (pow_pos hx.1 n) (pow_pos hy.1 n) hw ha hb s t

end QuantumCommon
