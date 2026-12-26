import CircleRigidity

/-! Lossless compression of a binary experiment to the first support. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}

/-- A single pair of channels works for both labels. Tensoring that
    pair also covers the empty block. -/
theorem binRebase (hx : ∀ i, IsQuantumState (X i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) (n : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (A : Fin 2 → Sq H),
      (A 0).PosDef ∧ (∀ i, IsQuantumState (A i)) ∧
      Exact (fun i => tensorPowerMat (X i) n) A ∧
      Exact A (fun i => tensorPowerMat (X i) n) := by
  have hd (i : Fin 2) : supportedIn (X i) (X 0) := by
    apply domain_of_range (hx i).1 (hx 0).1
    fin_cases i
    · exact le_rfl
    · exact hs
  obtain ⟨H, f, d, A, ha, hv, he, hr⟩ := frame_rebase_cut 0 hx hd
  exact ⟨Fin n → H, inferInstance, inferInstance, fun i => tensorPowerMat (A i) n,
    tensorPowerMat_posDef ha n, fun i => tensorPowerMat_isQuantumState (hv i) n,
    exact_power he n, exact_power hr n⟩

end QuantumCommon
