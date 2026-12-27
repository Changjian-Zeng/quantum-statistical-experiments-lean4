import LpiGrid

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D T : Type} [DecidableEq T] (V : T → Submodule ℂ (D → ℂ))

def Sheet (s : Finset T) : Submodule ℂ (D → ℂ) :=
  ⨅ i, ⨅ (_ : i ∉ s), V i

omit [DecidableEq T] in
theorem sheet_mono {s t : Finset T} (h : s ⊆ t) : Sheet V s ≤ Sheet V t := by
  refine le_iInf ?_
  intro i
  refine le_iInf ?_
  intro hi
  exact iInf_le_of_le i (iInf_le _ (fun hs => hi (h hs)))

theorem sheet_meet (s t : Finset T) :
    Sheet V s ⊓ Sheet V t ≤ Sheet V (s ∩ t) := by
  refine le_iInf ?_
  intro i
  refine le_iInf ?_
  intro hi
  by_cases h : i ∈ s
  · have ht : i ∉ t := fun ht => hi (mem_inter.mpr ⟨h,ht⟩)
    exact inf_le_of_right_le (iInf_le_of_le i (iInf_le _ ht))
  exact inf_le_of_left_le (iInf_le_of_le i (iInf_le _ h))

omit [DecidableEq T] in
theorem sheet_empty : Sheet V ∅ = ⨅ i, V i := by simp [Sheet]

variable [Fintype T]

theorem sheet_row (i : T) : Sheet V (univ.erase i) = V i := by
  refine le_antisymm (iInf_le_of_le i (iInf_le _ (notMem_erase _ _))) ?_
  refine le_iInf ?_
  intro j
  refine le_iInf ?_
  intro hj
  obtain rfl : j = i := by simpa using hj
  exact le_rfl

omit [DecidableEq T] in
theorem sheet_top : Sheet V univ = ⊤ := by simp [Sheet]

variable [Fintype D] [DecidableEq D]

theorem sheet_grid : Grid (fun s => Ortho (Sheet V s)) := by
  refine ⟨fun s => (ortho_spec _).2.1,?_,?_,?_⟩
  · intro s t h
    have hle : LinearMap.range (Ortho (Sheet V s)).mulVecLin ≤
        LinearMap.range (Ortho (Sheet V t)).mulVecLin := by
      rw [(ortho_spec _).2.2,(ortho_spec _).2.2]
      exact sheet_mono V h
    have hp := projection_mul_of_le (ortho_spec _).2.1 hle
    refine ⟨hp,?_⟩
    have ht := congrArg Matrix.conjTranspose hp
    rwa [Matrix.conjTranspose_mul,(ortho_spec _).1,(ortho_spec _).1] at ht
  · intro s t
    apply defect_meet _ _ _ (ortho_spec _).2.1 (ortho_spec _).2.1 (ortho_spec _).2.1
    rw [(ortho_spec _).2.2,(ortho_spec _).2.2,(ortho_spec _).2.2]
    exact sheet_meet V s t
  simp only [sheet_top]
  have h := projection_mul_of_le (ortho_spec (⊤ : Submodule ℂ (D → ℂ))).2.1
    (Q := (1:Sq D)) (by rw [(ortho_spec _).2.2]; exact le_top)
  rwa [Matrix.mul_one] at h

end LocalPolynomialInterpolation
