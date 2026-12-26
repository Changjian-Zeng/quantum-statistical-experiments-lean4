import QuantumCommon.OrderNonorth
import QuantumCommon.SharpPair

/-! The nonorthogonality condition on a returned pair is strictly
weaker than common support, already on qubits. This does not imply
strict inclusion of the two existential conversion predicates. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

theorem short_distinct_aux :
    ∃ K L : Sq Bit, IsQuantumState K ∧ IsQuantumState L ∧ K * L ≠ 0 ∧
      ¬ ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin := by
  let K := sharpRealPair 1 0 0
  let L := sharpRealPair (1/2) (1/2) (1/2)
  have hk : K * Kᴴ = K := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [K,sharpRealPair,Matrix.mul_apply,Fin.sum_univ_two]
  have hl : L * Lᴴ = L := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [L,sharpRealPair,Matrix.mul_apply,Fin.sum_univ_two,
        show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  refine ⟨K,L,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · simpa only [hk] using Matrix.posSemidef_self_mul_conjTranspose K
  · norm_num [K,sharpRealPair,trace,Fin.sum_univ_two]
  · simpa only [hl] using Matrix.posSemidef_self_mul_conjTranspose L
  · norm_num [L,sharpRealPair,trace,Fin.sum_univ_two]
  · intro h
    have h0 := congrArg (fun M : Sq Bit => M 0 0) h
    norm_num [K,L,sharpRealPair,Matrix.mul_apply,Fin.sum_univ_two] at h0
  · rintro ⟨v,hv,⟨u,hu⟩,⟨w,hw⟩⟩
    change K *ᵥ u = v at hu
    change L *ᵥ w = v at hw
    have h1 : v 1 = 0 := by
      rw [← hu]
      norm_num [K,sharpRealPair,mulVec,dotProduct,Fin.sum_univ_two]
    have h2 : v 0 = v 1 := by rw [← hw]; rfl
    apply hv
    funext i
    fin_cases i
    · exact h2.trans h1
    · exact h1

end QuantumCommon
