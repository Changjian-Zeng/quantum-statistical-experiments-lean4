import QuantumCommon.JdInitialWord

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
  {A P : Sq I} {c K : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem jdInitial_delta (A B : Sq I) (c : ℝ) (i : Fin k) :
    jdInitialWord (fun j => if i = j then c • A - B else A) =
      c • tensorPowerMat A k - jdInitialWord (fun j => if i = j then B else A) := by
  ext x y : 1
  have h (V : Sq I) :
      jdInitialWord (fun j => if i = j then V else A) x y =
        V (x i) (y i) * ∏ j ∈ Finset.univ.erase i, A (x j) (y j) := by
    simp only [jdInitialWord,Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ite_eq_left rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
  rw [Matrix.sub_apply,Matrix.smul_apply,tensorPowerMat_apply,h,h,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.sub_apply,Matrix.smul_apply,sub_mul,smul_mul_assoc]

theorem jdInitial_slot_weight (ha : 0 ≤ A) (h : JdWeight A P c) (i : Fin k) :
    JdWeight (tensorPowerMat A k) (jdInitialSlot P i) c := by
  have he : jdInitialSlot P i * tensorPowerMat A k * (jdInitialSlot P i)ᴴ =
      jdInitialWord (fun j => if i = j then P*A*Pᴴ else A) := by
    change jdInitialSlot P i * jdInitialWord (fun _ => A) * (jdInitialSlot P i)ᴴ = _
    unfold jdInitialSlot
    rw [jdInitial_word_star,jdInitial_word_mul,jdInitial_word_mul]
    congr 1
    funext j
    by_cases e : i = j <;> simp [e]
  unfold JdWeight
  rw [he,← sub_nonneg,← jdInitial_delta]
  apply jdInitial_word_pos
  intro j
  split
  · exact sub_nonneg.mpr h
  · exact ha

omit [Fintype I] in
theorem jdInitial_slot_herm (hp : P.IsHermitian) (i : Fin k) :
    (jdInitialSlot P i).IsHermitian := by
  rw [Matrix.IsHermitian,jdInitialSlot,jdInitial_word_star]
  congr 1
  funext j
  by_cases h : i = j <;> simp [h,hp.eq]

theorem jdInitial_slot_idem (he : P*P = P) (i : Fin k) :
    jdInitialSlot P i * jdInitialSlot P i = jdInitialSlot P i := by
  rw [jdInitialSlot,jdInitial_word_mul]
  congr 1
  funext j
  by_cases h : i = j <;> simp [h,he]

theorem jdInitial_slot_comm (P : Sq I) (i j : Fin k) :
    jdInitialSlot P i * jdInitialSlot P j = jdInitialSlot P j * jdInitialSlot P i := by
  unfold jdInitialSlot
  rw [jdInitial_word_mul,jdInitial_word_mul]
  congr 1
  funext t
  by_cases hi : i = t <;> by_cases hj : j = t <;> simp [hi,hj]

/-- All hypotheses for the first weighted square are inherited from one copy. -/
theorem jdInitial_tensor (ha : 0 ≤ A) (hp : P.IsHermitian) (he : P*P=P)
    (hK : 1 ≤ K) (hk : 1 ≤ k) (h : JdWeight A P (K^2)) :
    let U := (k:ℝ)⁻¹ • (1+∑ i : Fin k, jdInitialSlot P i)
    JdSector (tensorPowerMat P k) U (1+(k:ℝ)⁻¹) ∧
      JdWeight (tensorPowerMat A k) U ((K+1)^2) := by
  intro U
  constructor
  · rw [← jdInitial_slot_prod]
    exact jdInitial_meet (jdInitialSlot P) hk (jdInitial_slot_herm hp)
      (jdInitial_slot_idem he) (jdInitial_slot_comm P)
  · exact jdInitial (tensorPowerMat_posSemidef ha.posSemidef k).nonneg hK hk
      (jdInitialSlot P) (jdInitial_slot_weight ha h)

end QuantumCommon
