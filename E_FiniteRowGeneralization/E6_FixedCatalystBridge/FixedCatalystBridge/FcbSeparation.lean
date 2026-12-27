import FcbPauli

namespace FixedCatalystBridge
open Matrix QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped ComplexOrder MatrixOrder

def lossless (X : Fin 2 → Sq (Fin 2)) (n k : ℕ) :=
  ViaMemory k (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (X i) n)

theorem diag_word (p : Fin 2 → ℂ) (n : ℕ) :
    tensorPowerMat (diagonal p) n = diagonal (fun x : Fin n → Fin 2 => ∏ i, p (x i)) := by
  ext x y : 1
  rw [tensorPowerMat_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [diagonal_apply_ne _ h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne p hi)

theorem classical_lossless (n k : ℕ) : lossless (pauliA (1/4)) n k ↔ 1 ≤ k := by
  unfold lossless
  constructor
  · intro h
    by_contra! hk
    have e : k = 0 := by omega
    subst k
    obtain ⟨r,l,V,D,hs,_⟩ := h
    have ht (i) (j) : (V i j)ᴴ * V i j = 0 := by
      ext
      simp
    simp only [ht,Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  intro hk
  apply memory_mono hk
  simp only [pauliA,diag_word]
  exact (classical_memory_one _ _).mpr (exact_id _)

theorem pauli_memory_separation :
    SelfLaw (pauliA (1/4)) ∧ SelfLaw (pauliB (1/4)) ∧
    (∀ n k, lossless (pauliA (1/4)) n k ↔ 1 ≤ k) ∧
    (∀ n k, lossless (pauliB (1/4)) n k ↔ n+1 ≤ k) ∧
    ∀ n, 0 < n → lossless (pauliA (1/4)) n 1 ∧ ¬ lossless (pauliB (1/4)) n 1 := by
  have ha : pauliA (1/4) 0 ≠ pauliA (1/4) 1 := by
    intro e
    have h := congrArg (fun M : Sq (Fin 2) => M 0 0) e
    norm_num [pauliA] at h
  have hb : pauliB (1/4) 0 ≠ pauliB (1/4) 1 := fun e => pauli_noncommute (by rw [e])
  have law (n k : ℕ) : lossless (pauliB (1/4)) n k ↔ n+1 ≤ k :=
    qubit_power_memory_iff _ (fun i => (pauli_b_state i).1.posSemidef) 0 1
      (pauli_b_state 0).1 pauli_noncommute
  refine ⟨self_tables pauli_a_state ha,self_tables pauli_b_state hb,classical_lossless,law,?_⟩
  intro n hn
  rw [classical_lossless,law]
  omega

end FixedCatalystBridge
