import QuantumCommon.MeanDualSharp
import QuantumCommon.MeanDualFrame

/-! Sharpness persists for faithful rows, arbitrarily close to zero
loss in the moment and with fixed input and output dimensions. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000

def meanBiased (p : ℝ) (i : Fin 2) : Sq (Fin 2) := bernState (if i = 0 then p else 1-p)

theorem mean_biased_exact {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (∀ i, IsFaithfulState (meanBiased p i)) ∧ (∀ i, IsFaithfulState (meanBitErased i)) ∧
    Exact (meanBiased p) meanBitErased := by
  have ha (i : Fin 2) : IsFaithfulState (meanBiased p i) := by
    apply mean_frame_input
    rcases hp with ⟨h₀,h₁⟩
    split
    · exact ⟨h₀,h₁⟩
    · constructor <;> linarith
  have hb (i : Fin 2) : IsFaithfulState (meanBitErased i) := by
    have e : meanBitErased i = bernState (1/2) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        norm_num [meanBitErased,bernState,bernLaw,diagonal_apply,Matrix.one_apply]
    rw [e]
    exact mean_frame_input (by constructor <;> norm_num)
  refine ⟨ha,hb,CPTPMap.depolarizing _ _,fun i => ?_⟩
  rw [CPTPMap.depolarizing_apply,(ha i).2,one_mul,Fintype.card_fin,meanBitErased]
  norm_num

theorem mean_biased_sum (p : ℝ) : (∑ i, meanBiased p i) = 1 := by
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [meanBiased,bernState,bernLaw,diagonal_apply,Matrix.one_apply]

theorem mean_biased_moment (p : ℝ) :
    (∑ i, meanBiased p i).trace.re * (meanMoment (meanBiased p) - meanMoment meanBitErased) =
      2*(2*p-1)^2 := by
  have e : mpow (1 : Sq (Fin 2)) (-1/2) = 1 := by
    have z := mpow_mpow (PosDef.one : (1 : Sq (Fin 2)).PosDef) 0 (-1/2)
    rwa [zero_mul,frame_mpow_zero PosDef.one] at z
  rw [mean_bit_moment.2.1,meanMoment,mean_biased_sum,Fin.sum_univ_two]
  simp only [meanPair,e,Matrix.one_mul,Matrix.mul_one]
  norm_num [meanBiased,bernState,bernLaw,trace_fin_two,diagonal_mul_diagonal,
    Complex.mul_re,Complex.sub_re,Complex.sub_im]
  ring

theorem mean_biased_lower (p : ℝ) (U : CPTPMap (Fin 2) (Fin 2)) :
    (2*p-1)^2/2 ≤ ∑ i, ((meanBiased p i - U.apply (meanBitErased i)) * meanBitInput 0).trace.re ^ 2 := by
  have a (x : ℝ) : (bernState x * meanBitInput 0).trace.re = x := by
    norm_num [bernState,bernLaw,meanBitInput,letterState,diagonal_mul_diagonal,trace_fin_two]
  have z : meanBitErased 1 = meanBitErased 0 := rfl
  rw [Fin.sum_univ_two,z]
  simp only [Matrix.sub_mul,trace_sub,Complex.sub_re,meanBiased,a,ite_true,
    ite_eq_right (show (1:Fin 2) ≠ 0 by decide)]
  nlinarith only [sq_nonneg ((U.apply (meanBitErased 0) * meanBitInput 0).trace.re - 1/2)]

theorem mean_faithful_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Fin 2 → Sq (Fin 2), (∀ i, IsFaithfulState (A i)) ∧
      (∀ i, IsFaithfulState (B i)) ∧ Exact A B ∧ (∃ U, MeanAccuracy A B U) ∧
      meanMoment A - meanMoment B ∈ Set.Ioo (0:ℝ) ε ∧
      (∑ i, A i).trace.re * (meanMoment A - meanMoment B) ∈ Set.Ioo (0:ℝ) ε ∧
      ∃ E : Fin 2 → Sq (Fin 2), (∀ i, BinaryEffect (E i)) ∧
        ∀ c : ℝ, 4 < c → ∀ U : CPTPMap (Fin 2) (Fin 2),
          (∑ i, A i).trace.re * (meanMoment A - meanMoment B) <
            c * (∑ i, ((A i - U.apply (B i)) * E i).trace.re ^ 2) := by
  let t := min (1/2:ℝ) (ε/2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht₁ : t ≤ 1/2 := min_le_left _ _
  have ht₂ : t ≤ ε/2 := min_le_right _ _
  let p := (1+t)/2
  have e : 2*p-1=t := by dsimp [p]; ring
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := by dsimp [p]; constructor <;> linarith
  obtain ⟨ha,hb,h⟩ := mean_biased_exact hp
  have hd : 2 * t ^ 2 ∈ Set.Ioo (0:ℝ) ε := by
    constructor
    · positivity
    · nlinarith only [hε,ht₂,mul_le_mul_of_nonneg_left ht₁ ht.le]
  refine ⟨meanBiased p,meanBitErased,ha,hb,h,
    mean_test_restore (fun i => (ha i).1.posSemidef) (fun i => (hb i).1.posSemidef) h,
    ?_,?_,fun _ => meanBitInput 0,fun _ => mean_bit_effect,?_⟩
  · have g := mean_biased_moment p
    rw [mean_biased_sum,e] at g
    norm_num at g
    constructor <;> linarith only [g,hd.1,hd.2]
  · rwa [mean_biased_moment,e]
  · intro c hc U
    rw [mean_biased_moment]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mean_biased_lower p U)
      (show 0 ≤ c by linarith))
    rw [e]
    nlinarith only [mul_lt_mul_of_pos_right hc (pow_pos ht 2)]

end QuantumCommon
