import SpcTail
import SpcUnpack

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open scoped Classical
variable {T D I : Type} [Fintype D] [DecidableEq D] [Fintype T]
  [Fintype I] [DecidableEq I] {m n r : ℕ}

theorem path_fix (P : T → Sq D) (X : T → Sq I) (k l : ℕ)
    (hl : Fintype.card T * k ≤ l+1) (A : Fin m → Sq D) (ha : validWord P (fun _ => k) A)
    (V : Matrix (Fin r × (Fin m → D)) (Fin n → I) ℂ) (s : Finset T)
    (hs : ∀ i, k ≤ HitCount (P i) A → i ∈ s) (i : T) :
    let M := ((1:Sq (Fin r)) ⊗ₖ SlotTensor A) * V * (1-SpanCut X n s)
    ((1:Sq (Fin r)) ⊗ₖ RareProj (P i) m l) * M * Tens n (X i) = M * Tens n (X i) := by
  dsimp only
  obtain ⟨b,hb⟩ := ha
  rcases hb i with h|⟨h,hf⟩
  · have e := trim_column_kills X n s i (hs i h)
    change SpanCut X n s * Tens n (X i) = _ at e
    simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,e]
    simp [tensorPowerMat]
  let S := univ.filter fun j => b j ≠ 0
  have hc : S.card ≤ ∑ j, b j := by
    unfold S
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun j _ => by split <;> omega
  simp only [sum_const,card_univ,smul_eq_mul] at h
  have he := rare_fix (P i) A l S (by omega) (fun j hj => hf j (by simpa [S] using hj))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,he,Matrix.one_mul]

theorem effect_read (K : Matrix (Fin r × D) I ℂ) (A : Sq D) (X : Sq I) :
    let M := ((1:Sq (Fin r)) ⊗ₖ A) * K
    (Mᴴ * M * X).trace = (Aᴴ * A * (bundle K).apply X).trace := by
  dsimp only
  rw [← bundle_gram,← CPMap.apply_trace,bundle_act,Matrix.trace_mul_cycle]

theorem trunc_delta {G H : Type} [Fintype G] [Fintype H] (M : G → Matrix H I ℂ)
    (V : Matrix H I ℂ) (E : G → Sq I) (h : ∑ a, M a = V)
    {t : ℝ} (ht : ∀ a, ‖M a * E a‖ ≤ t) :
    ‖(∑ a, M a * (1-E a))-V‖ ≤ Fintype.card G * t := by
  simp only [Matrix.mul_sub,Matrix.mul_one,sum_sub_distrib,h,sub_right_comm V,sub_self,
    zero_sub,norm_neg]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := univ) (fun a _ => ht a))

end SupportCompletion
