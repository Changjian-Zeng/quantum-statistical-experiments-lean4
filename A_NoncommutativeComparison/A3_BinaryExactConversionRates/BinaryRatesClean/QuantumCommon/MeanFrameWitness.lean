import QuantumCommon.MeanWitness
import QuantumCommon.OrderNonorth
import QuantumCommon.SupportGap

/-! For two labels the anchored nonorthogonality test is independent
of the chosen anchor and agrees with the original overlap policy. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem frame_overlap_swap {A B : Sq I} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hne : A*B ≠ 0) : B*A ≠ 0 := by
  intro h
  have e := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,ha.1.1.eq,hb.1.1.eq,conjTranspose_zero] at e
  exact hne e

omit [DecidableEq I] in
theorem frame_overlap_self {A : Sq I} (ha : IsQuantumState A) : A*A ≠ 0 := by
  intro h
  have he : Aᴴ * A = 0 := by rw [ha.1.1.eq,h]
  have ht := ha.2
  rw [Matrix.conjTranspose_mul_self_eq_zero.mp he,trace_zero] at ht
  exact zero_ne_one ht

theorem frame_witness_overlap (i : Fin 2) (X : Fin 2 → Sq I) (Y : Fin 2 → Sq J) :
    witnessBlocks i X Y = overlapBlocks X Y := by
  funext n m
  apply propext
  constructor
  · rintro (h|⟨K,f,d,D,hk,he,h⟩)
    · exact overlap_contains_shared (ordinary_shared h)
    have e : binaryRows (D 0) (D 1) = D := by
      funext j
      fin_cases j <;> rfl
    refine ⟨K,f,d,D 0,D 1,hk 0,hk 1,?_,by rwa [e]⟩
    fin_cases i
    · exact he 1
    · exact frame_overlap_swap (hk 1) (hk 0) (he 0)
  · rintro ⟨K,f,d,A,B,ha,hb,he,h⟩
    refine Or.inr ⟨K,f,d,binaryRows A B,?_,?_,h⟩
    · intro j
      fin_cases j
      · exact ha
      · exact hb
    · intro j
      fin_cases i <;> fin_cases j
      · exact frame_overlap_self ha
      · exact he
      · exact frame_overlap_swap ha hb he
      · exact frame_overlap_self hb

end QuantumCommon
