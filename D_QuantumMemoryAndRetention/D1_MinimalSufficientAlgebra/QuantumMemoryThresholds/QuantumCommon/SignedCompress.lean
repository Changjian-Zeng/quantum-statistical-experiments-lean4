import QuantumCommon.SynthesisCore

/-! Compression to a shared support, with genuine channels in both directions. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder

theorem compress_shared {a h : ℕ} {X : Experiment h a}
    (hh : 0 < h) (hx : IsValidExperiment X)
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) :
    ∃ r : ℕ, ∃ Z : Experiment h r, IsFaithfulExperiment Z ∧
      ExactConvertible X Z ∧ ExactConvertible Z X := by
  let j : Fin h := ⟨0, hh⟩
  obtain ⟨K,hk,hpr⟩ := orthogonalSection (X j)
  let P := X j * K
  have hP : IsOrthProj P := by
    have heq : Pᴴ * P = P := hpr
    have hh' : Pᴴ = P := by
      have hp' := congrArg Matrix.conjTranspose heq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, heq] at hp'
      exact hp'.symm
    exact ⟨hh', by rwa [hh'] at heq⟩
  have hleft (i : Fin h) : P * X i = X i := by
    apply Matrix.ext_of_mulVec_single
    intro k
    let v : Fin a → ℂ := Pi.single k 1
    have hmem : X i *ᵥ v ∈ LinearMap.range (X j).mulVecLin :=
      (he i j).le ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := hmem
    change X j *ᵥ w = X i *ᵥ v at hw
    change (P * X i) *ᵥ v = X i *ᵥ v
    rw [← Matrix.mulVec_mulVec,← hw,Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ w) hk
  have hright (i : Fin h) : X i * P = X i := by
    have h := congrArg Matrix.conjTranspose (hleft i)
    rwa [Matrix.conjTranspose_mul, (hx i).1.1.eq, hP.1.eq] at h
  let r := orthProjRank P hP
  let E : Matrix (Fin a) (Fin r) ℂ := orthProjRangeIsometry hP
  have hEE : Eᴴ * E = 1 ∧ E * Eᴴ = P ∧ P * E = E := orthProjRangeIsometry_props hP
  obtain ⟨hiso,hproj,hPE⟩ := hEE
  let Z : Experiment h r := fun i => Eᴴ * X i * E
  have hf (i : Fin h) : IsFaithfulState (Z i) := by
    have hps : (Z i).PosSemidef :=
      ((zero_psd_iff _).mp (hx i).1).conjTranspose_mul_mul_same E
    refine ⟨(zero_pd_iff _).mpr (hps.posDef_iff_isUnit.mpr ?_), ?_⟩
    · apply Matrix.mulVec_surjective_iff_isUnit.mp
      intro y
      have hmem : E *ᵥ y ∈ LinearMap.range (X i).mulVecLin := by
        apply (he j i).le
        refine ⟨K *ᵥ (E *ᵥ y),?_⟩
        change X j *ᵥ (K *ᵥ (E *ᵥ y)) = _
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
        exact congrArg (fun M => M *ᵥ y) hPE
      obtain ⟨v,hv⟩ := hmem
      change X i *ᵥ v = E *ᵥ y at hv
      refine ⟨Eᴴ *ᵥ v, ?_⟩
      dsimp only [Z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ E Eᴴ, hproj,
        Matrix.mul_assoc, hright i, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]
    · dsimp only [Z]
      rw [Matrix.trace_mul_cycle,hproj,hleft i,(hx i).2]
  refine ⟨r,Z,hf,⟨isometryCompressCPTP E P hP hproj (Z j) (hf j).isDensityMatrix,
    fun i => isometryCompressCPTP_apply_of_supported E P hP hproj _ _ (hleft i)⟩,
    ⟨isometryEmbedCPTP E hiso,?_⟩⟩
  intro i
  rw [isometryEmbedCPTP_apply]
  change E * (Eᴴ * X i * E) * Eᴴ = X i
  rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E, hproj, hleft i,
    Matrix.mul_assoc, hproj, hright i]

end QuantumCommon
