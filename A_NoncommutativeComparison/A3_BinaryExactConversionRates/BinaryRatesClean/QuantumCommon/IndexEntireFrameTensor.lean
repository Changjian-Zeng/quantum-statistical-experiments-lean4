import QuantumCommon.MeanBasic
import QuantumCommon.Laws

/-! Tensor powers of a simultaneous congruence frame, including the empty word. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder

variable {I : Type} {a b : I → ℝ}

theorem indexMean_law (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (s : ℝ) (n : ℕ) (w : Fin n → I) :
    law (fun i => edgeSeg (a i) (b i) s) n w = edgeSeg (law a n w) (law b n w) s := by
  unfold law
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [edgeSeg]
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih]
    exact edge_seg_mul (ha _) (hb _) (Finset.prod_nonneg fun _ _ => ha _)
      (Finset.prod_nonneg fun _ _ => hb _) s

variable [Fintype I] [DecidableEq I] {A B M V : Sq I} {s : ℝ}

theorem indexMean_unit (h : IsUnit V) (n : ℕ) : IsUnit (tensorPowerMat V n) := by
  obtain ⟨U,rfl⟩ := h
  refine ⟨⟨tensorPowerMat (U : Sq I) n, tensorPowerMat (↑U⁻¹ : Sq I) n, ?_, ?_⟩, rfl⟩
  · rw [tensorPowerMat_mul, Units.mul_inv, tensorPowerMat_one]
  · rw [tensorPowerMat_mul, Units.inv_mul, tensorPowerMat_one]

theorem indexMean_pairField (V : Sq I) (a : I → ℝ) (n : ℕ) :
    tensorPowerMat (pairField V a) n = pairField (tensorPowerMat V n) (law a n) := by
  rw [pairField, pairField, tensorPowerMat_conjTranspose, ← law_diag,
    tensorPowerMat_mul, tensorPowerMat_mul]

/-- The entire mean witness is preserved, without faithfulness or restrictions on the parameter. -/
theorem indexMean_tensorPower (h : HasMean A B s M) (n : ℕ) :
    HasMean (tensorPowerMat A n) (tensorPowerMat B n) s (tensorPowerMat M n) := by
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := h
  refine ⟨tensorPowerMat V n, law a n, law b n, indexMean_unit hv n,
    law_nonneg a n ha, law_nonneg b n hb, indexMean_pairField V a n, indexMean_pairField V b n, ?_⟩
  rw [operatorPath, operatorPath, indexMean_pairField]
  exact congrArg (pairField (tensorPowerMat V n)) (funext (indexMean_law ha hb s n))

end QuantumCommon
