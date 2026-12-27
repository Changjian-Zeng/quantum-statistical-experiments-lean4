import NxZeroPad

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D
local notation "Fresh" => (Fin K → D)
local notation "Extra" => (Fin (2*g) → D)
local notation "All" => (Fresh × (W × Side) × Extra)

theorem zero_join (hy : ∀ i, IsQuantumState (Y i)) (F : CPTPMap All W)
    (hg : ∀ k, slotDegree (3*g) ((F.kraus k).submatrix id (balOrd _ _ _ _)))
    (hf : ∀ k i, let Z := Tens K (Y i) ⊗ₖ
        ((RareProj (P i) m l ⊗ₖ Tens b (Y i)) ⊗ₖ Tens (2*g) (Y i))
      Tens m (P i) * F.kraus k * Z = F.kraus k * Z) :
    SuppliedAt P Y m l (K+b+2*g) (3*g) := by
  let R (i : T) := Tens m (P i)
  let X (i : T) := RareProj (P i) m l
  let A (i : T) := Tens K (Y i) ⊗ₖ ((X i ⊗ₖ Tens b (Y i)) ⊗ₖ Tens (2*g) (Y i))
  let B (i : T) := Tens K (Y i) ⊗ₖ (Tens b (Y i) ⊗ₖ Tens (2*g) (Y i))
  obtain ⟨M,hd,hM,_⟩ := balance_reorder_channel F R A hg hf
  have h (k : Fin M.krausLen) (i : T) :
      R i * M.kraus k * (X i ⊗ₖ B i) = M.kraus k * (X i ⊗ₖ B i) := by
    specialize hM k i
    unfold A at hM
    rw [zero_reorder] at hM
    exact hM
  obtain ⟨Ψ,hΨ,hz⟩ := zero_side_pre M hd R X B (fun i => Tens (K+b+2*g) (Y i))
    (fun i => (tensorPowerMat_isQuantumState (hy i) _).1) h (zero_split Y K b g)
  exact supplied_cut Ψ hΨ hz

theorem zero_domain {A V : Sq D} (he : V * A = A) (K : ℕ) :
    LinearMap.range (Tens K A).mulVecLin ≤ exclusionDomain V K 0 := by
  apply le_iSup_of_le (∅ : Finset (Fin K))
  apply le_iSup_of_le (show (∅ : Finset (Fin K)).card ≤ 0 by simp)
  simp only [notMem_empty,ite_false]
  have h : Tens K V * Tens K A = Tens K A := by rw [← tens_mul,he]
  rintro _ ⟨x,rfl⟩
  refine ⟨Tens K A *ᵥ x,?_⟩
  change Tens K V *ᵥ (Tens K A *ᵥ x) = Tens K A *ᵥ x
  rw [mulVec_mulVec,h]

end NoncommutingTargetRates
