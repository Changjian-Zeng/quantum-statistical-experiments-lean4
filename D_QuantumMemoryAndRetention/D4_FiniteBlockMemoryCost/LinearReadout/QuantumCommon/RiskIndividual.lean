import QuantumCommon.TaskConclusion
import QuantumCommon.Memory

/-! Pull finite tests back through the decoders of one exact memory channel. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F : Type} [Fintype F] [DecidableEq F]

theorem risk_pull_test {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
    (D : CPTPMap G F) (M : I → Matrix F F ℂ)
    (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1) :
    ∃ N : I → Matrix G G ℂ, (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧
      ∀ R : Matrix G G ℂ, testRow N R = testRow M (D.apply R) := by
  let N := fun i => ∑ j, (D.kraus j)ᴴ * M i * D.kraus j
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i
    exact Matrix.posSemidef_sum _ fun j _ => (hm i).conjTranspose_mul_mul_same _
  · unfold N
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one, D.trace_preserving]
  · intro R
    funext i
    have he (K : Matrix F G ℂ) :
        (Kᴴ * M i * K * R).trace = (M i * (K * R * Kᴴ)).trace := by
      rw [Matrix.mul_assoc Kᴴ, Matrix.mul_assoc Kᴴ, trace_mul_comm Kᴴ]
      simp only [Matrix.mul_assoc]
    simp only [testRow, N, CPTPMap.apply, CPMap.apply, Matrix.sum_mul, Matrix.mul_sum,
      trace_sum, he]

theorem risk_individual {T : Type} {Z : T → Type} [∀ t, Fintype (Z t)]
    {k : ℕ} {X Y : Matrix F F ℂ} {U V : (t : T) → Z t → ℝ}
    (h : ViaMemory k ![X,Y] ![X,Y])
    (hm : ∀ t, ∃ M : Z t → Matrix F F ℂ, (∀ i, (M i).PosSemidef) ∧
      (∑ i, M i = 1) ∧ testRow M X = U t ∧ testRow M Y = V t) :
    cpTaskRecord X Y k U V := by
  obtain ⟨r,l,A,D,ha,hd⟩ := h
  let B : Fin r → CPMap F (Fin k) := fun j => ⟨l j, A j⟩
  refine ⟨Fin r, inferInstance, B, ha, ?_⟩
  intro t
  obtain ⟨M,hp,hs,hx,hy⟩ := hm t
  choose N hn hN he using fun j => risk_pull_test (D j) M hp hs
  have hw (R : Matrix F F ℂ) (hr : ∑ j, (D j).apply ((B j).apply R) = R) :
      (fun i => ∑ j, testRow (N j) ((B j).apply R) i) = testRow M R := by
    funext i
    simp only [he]
    simp only [testRow, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, hr]
  exact ⟨N,hn,hN,(hw X (hd 0)).trans hx,(hw Y (hd 1)).trans hy⟩

end QuantumCommon

