import QuantumCommon.MeanAccuracy

/-! Sharpness of the constant in binary reconstruction tests. A
single two-outcome test, fixed before the reverse channel is chosen,
witnesses a best possible factor of four. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

def meanBitInput (i : Fin 2) : Sq (Fin 2) := letterState i

def meanBitErased (_ : Fin 2) : Sq (Fin 2) := ((1/2:ℝ):ℂ) • (1 : Sq (Fin 2))

theorem mean_bit_erase :
    (∀ i, IsQuantumState (meanBitInput i)) ∧ (∀ i, IsQuantumState (meanBitErased i)) ∧
    Exact meanBitInput meanBitErased := by
  let T := CPTPMap.depolarizing (Fin 2) (Fin 2)
  have h (i : Fin 2) : T.apply (meanBitInput i) = meanBitErased i := by
    rw [show T = CPTPMap.depolarizing (Fin 2) (Fin 2) from rfl,CPTPMap.depolarizing_apply,
      meanBitInput,(letter_state i).2,one_mul,Fintype.card_fin,meanBitErased]
    norm_num
  exact ⟨letter_state, fun i => h i ▸ T.apply_isQuantumState (letter_state i),T,h⟩

theorem mean_bit_sum :
    (∑ i, meanBitInput i) = 1 ∧ (∑ i, meanBitErased i) = 1 := by
  constructor
  · rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [meanBitInput,letterState,Matrix.one_apply,diagonal_apply]
  · rw [Fin.sum_univ_two,meanBitErased,meanBitErased,← add_smul,← Complex.ofReal_add,
      show (1/2:ℝ)+1/2=1 by norm_num,Complex.ofReal_one,one_smul]

theorem mean_bit_effect : BinaryEffect (meanBitInput 0) := by
  have h := mean_bit_sum.1
  rw [Fin.sum_univ_two] at h
  refine ⟨(letter_state _).1,?_⟩
  rw [← h,add_sub_cancel_left]
  exact (letter_state _).1

theorem mean_bit_project (i j : Fin 2) :
    meanBitInput i * meanBitInput j = if i = j then meanBitInput i else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [meanBitInput,letterState,diagonal_mul_diagonal,diagonal_apply]

theorem mean_bit_moment :
    meanMoment meanBitInput = 2 ∧ meanMoment meanBitErased = 1 ∧
    (∑ i, meanBitInput i).trace.re * (meanMoment meanBitInput - meanMoment meanBitErased) = 2 := by
  have e : mpow (1 : Sq (Fin 2)) (-1/2) = 1 := by
    have z := mpow_mpow (PosDef.one : (1 : Sq (Fin 2)).PosDef) 0 (-1/2)
    rwa [zero_mul,frame_mpow_zero PosDef.one] at z
  have a : meanMoment meanBitInput = 2 := by
    have ht (i : Fin 2) : (meanBitInput i).trace = 1 := (letter_state i).2
    rw [meanMoment]
    simp only [mean_bit_sum.1,meanPair,e,Matrix.one_mul,Matrix.mul_one,mean_bit_project,
      ite_true,ht,Complex.one_re]
    norm_num
  have b : meanMoment meanBitErased = 1 := by
    rw [meanMoment,mean_bit_sum.2]
    simp only [meanBitErased,mean_pair_scale,
      mean_pair_reference (PosDef.one : (1 : Sq (Fin 2)).PosDef)]
    norm_num
  refine ⟨a,b,?_⟩
  rw [a,b,mean_bit_sum.1]
  norm_num

theorem mean_bit_lower (U : CPTPMap (Fin 2) (Fin 2)) :
    (1:ℝ)/2 ≤ ∑ i, ((meanBitInput i - U.apply (meanBitErased i)) * meanBitInput 0).trace.re ^ 2 := by
  have h : (meanBitInput 0).trace = 1 := (letter_state _).2
  have z : meanBitErased 1 = meanBitErased 0 := rfl
  rw [Fin.sum_univ_two,z]
  simp only [Matrix.sub_mul,trace_sub,mean_bit_project,ite_true,ite_eq_right (show (1:Fin 2) ≠ 0 by decide),
    h,trace_zero,Complex.sub_re,Complex.one_re,Complex.zero_re]
  nlinarith only [sq_nonneg ((U.apply (meanBitErased 0) * meanBitInput 0).trace.re - 1/2)]

theorem mean_test_sharp (c : ℝ) (hc : 4 < c) :
    (∀ i, IsQuantumState (meanBitInput i)) ∧ (∀ i, IsQuantumState (meanBitErased i)) ∧
    Exact meanBitInput meanBitErased ∧
    (∃ U, MeanAccuracy meanBitInput meanBitErased U) ∧
    ∃ E : Fin 2 → Sq (Fin 2), (∀ i, BinaryEffect (E i)) ∧
      ∀ U : CPTPMap (Fin 2) (Fin 2),
        (∑ i, meanBitInput i).trace.re * (meanMoment meanBitInput - meanMoment meanBitErased) <
          c * (∑ i, ((meanBitInput i - U.apply (meanBitErased i)) * E i).trace.re ^ 2) := by
  obtain ⟨ha,hb,h⟩ := mean_bit_erase
  refine ⟨ha,hb,h,mean_test_restore (fun i => (ha i).1) (fun i => (hb i).1) h,
    fun _ => meanBitInput 0,fun _ => mean_bit_effect,?_⟩
  intro U
  rw [mean_bit_moment.2.2]
  exact lt_of_lt_of_le (show 2 < c * ((1:ℝ)/2) by linarith)
    (mul_le_mul_of_nonneg_left (mean_bit_lower U) (by linarith))

end QuantumCommon
