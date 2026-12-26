import QuantumCommon.BinFlag

/-! Optimal one-sided tests, including collective tests on an arbitrary
finite number of copies and the empty block. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {X Z : Sq I}

def binFlagProj (Z : Sq I) : Sq I := arcOrbitProj (LinearMap.range Z.mulVecLin)

def binMiss (X Z : Sq I) : ℝ := (binFlagProj Z * X).trace.re

theorem binFlagProj_effect (Z : Sq I) : BinaryEffect (binFlagProj Z) :=
  ⟨arcOrbitProj_pos _, arcOrbitProj_complement _⟩

theorem binFlagProj_fix (Z : Sq I) : binFlagProj Z * Z = Z := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  exact arcOrbitProj_fix ⟨_,rfl⟩

theorem binFlagProj_factor (Z : Sq I) : ∃ R : Sq I, binFlagProj Z = Z * R := by
  obtain ⟨K,hK,_⟩ := orthogonalSection Z
  refine ⟨K * binFlagProj Z, ?_⟩
  rw [← Matrix.mul_assoc]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨v,hv⟩ := arcOrbitProj_mem (LinearMap.range Z.mulVecLin)
    (Pi.single i 1)
  change Z *ᵥ v = binFlagProj Z *ᵥ Pi.single i (1:ℂ) at hv
  rw [← hv, Matrix.mulVec_mulVec, hK]

theorem binMiss_data (hx : IsQuantumState X) :
    BinaryEffect (1-binFlagProj Z) ∧ ((1-binFlagProj Z)*Z).trace = 0 ∧
    ((1-binFlagProj Z)*X).trace = ((1-binMiss X Z:ℝ):ℂ) ∧
    0 ≤ binMiss X Z ∧ binMiss X Z ≤ 1 := by
  have he := binFlagProj_effect Z
  refine ⟨he.compl, ?_, ?_, he.prob hx⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, binFlagProj_fix, sub_self, trace_zero]
  · rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hx.2, Complex.ofReal_sub,
      Complex.ofReal_one, he.trace_real hx]
    rfl

theorem binMiss_lt (hx : IsQuantumState X)
    (h : ¬ LinearMap.range X.mulVecLin ≤ LinearMap.range Z.mulVecLin) :
    binMiss X Z < 1 := by
  obtain ⟨he,_,ht,_,hu⟩ := binMiss_data (Z := Z) hx
  refine hu.lt_of_ne fun heq => h ?_
  have hh := (positive_trace_product he.1 hx.1).2.mp (ht.trans (by simp [heq]))
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hh
  rintro _ ⟨v,rfl⟩
  change X *ᵥ v ∈ _
  rw [hh, ← Matrix.mulVec_mulVec]
  exact arcOrbitProj_mem _ _

theorem binMiss_power (j : ℕ) (hx : IsQuantumState X) (Z : Sq I) :
    (tensorPowerMat (binFlagProj Z) j * tensorPowerMat X j).trace =
      ((binMiss X Z ^ j : ℝ) : ℂ) := by
  rw [tensorPowerMat_mul, tensorPowerMat_trace, Complex.ofReal_pow,
    (binFlagProj_effect Z).trace_real hx]
  rfl

theorem binFlagProj_joint (j : ℕ) (Z : Sq I) :
    BinaryEffect (1 - tensorPowerMat (binFlagProj Z) j) ∧
      ((1 - tensorPowerMat (binFlagProj Z) j) * tensorPowerMat Z j).trace = 0 := by
  let P := tensorPowerMat (binFlagProj Z) j
  have hp : P.PosSemidef := tensorPowerMat_posSemidef (binFlagProj_effect Z).1 j
  have hi : P * P = P := by
    unfold P binFlagProj
    rw [tensorPowerMat_mul, arcOrbitProj_idem]
  have hc : (1-P).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rwa [conjTranspose_sub, conjTranspose_one, hp.1.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at h
  refine ⟨BinaryEffect.compl (show BinaryEffect P from ⟨hp,hc⟩), ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, tensorPowerMat_mul, binFlagProj_fix, sub_self, trace_zero]

/-- A collective effect which never fires on Z cannot fire on its support. -/
theorem binFlagProj_order (j : ℕ) (hz : IsQuantumState Z)
    {D : Sq (Fin j → I)} (hd : BinaryEffect D)
    (hh : (D * tensorPowerMat Z j).trace = 0) :
    (1 - D - tensorPowerMat (binFlagProj Z) j).PosSemidef := by
  let P := tensorPowerMat (binFlagProj Z) j
  have hp : P.PosSemidef := tensorPowerMat_posSemidef (binFlagProj_effect Z).1 j
  have hi : P * P = P := by
    unfold P binFlagProj
    rw [tensorPowerMat_mul, arcOrbitProj_idem]
  have he : D * P = 0 := by
    have h := (positive_trace_product hd.1 (tensorPowerMat_posSemidef hz.1 j)).2.mp hh
    obtain ⟨R,hr⟩ := binFlagProj_factor Z
    unfold P
    rw [hr, ← tensorPowerMat_mul, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  have he' : P * D = 0 := by
    simpa only [conjTranspose_mul, hp.1.eq, hd.1.1.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose he
  have h₁ : (1-D) * P = P := by rw [Matrix.sub_mul, Matrix.one_mul, he, sub_zero]
  have h₂ : P * (1-D) = P := by rw [Matrix.mul_sub, Matrix.mul_one, he', sub_zero]
  have hc := hd.2.conjTranspose_mul_mul_same (1-P)
  rw [conjTranspose_sub, conjTranspose_one, hp.1.eq, Matrix.sub_mul, Matrix.one_mul, h₂,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h₁, hi, sub_self, sub_zero] at hc
  exact hc

theorem binMiss_optimal (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    {D : Sq (Fin j → I)} (hd : BinaryEffect D)
    (hh : (D * tensorPowerMat Z j).trace = 0) :
    binMiss X Z ^ j ≤ ((1 - D) * tensorPowerMat X j).trace.re := by
  have hp := (positive_trace_product (binFlagProj_order j hz hd hh)
    (tensorPowerMat_posSemidef hx.1 j)).1
  rw [Matrix.sub_mul, trace_sub, binMiss_power j hx, sub_nonneg] at hp
  exact (Complex.le_def.mp hp).1

end QuantumCommon
