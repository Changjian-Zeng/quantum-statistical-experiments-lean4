import QuantumCommon.TaskConclusion

/-! Padding the outputs of a finite instrument without changing its classical labels. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {T F : Type} {Z : T → Type} [Fintype F] [DecidableEq F] [∀ t, Fintype (Z t)]

/-- Each label has its own output dimension, possibly zero, bounded by the same cap. -/
def variableRecord (P Q : Matrix F F ℂ) (d : ℕ) (X Y : (t : T) → Z t → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (m : J → ℕ) (A : (j : J) → CPMap F (Fin (m j))),
    (∀ j, m j ≤ d) ∧ (∑ j, (A j).krausSum = 1) ∧
    ∀ t, ∃ M : (j : J) → Z t → Matrix (Fin (m j)) (Fin (m j)) ℂ,
      (∀ j i, (M j i).PosSemidef) ∧ (∀ j, ∑ i, M j i = 1) ∧
      (fun i => ∑ j, testRow (M j) ((A j).apply P) i) = X t ∧
      (fun i => ∑ j, testRow (M j) ((A j).apply Q) i) = Y t

theorem variable_iff [∀ t, Nonempty (Z t)] {P Q : Matrix F F ℂ} {d : ℕ}
    {X Y : (t : T) → Z t → ℝ} :
    variableRecord P Q d X Y ↔ cpTaskRecord P Q d X Y := by
  constructor
  · rintro ⟨J,inst,m,A,hd,ha,h⟩
    let V : (j : J) → Matrix (Fin d) (Fin (m j)) ℂ :=
      fun j => padMatrix (Fin.castLEEmb (hd j))
    have hv (j) : (V j)ᴴ * V j = 1 := pad_isometry _
    let B : J → CPMap F (Fin d) := fun j =>
      ⟨(A j).krausLen, fun r => V j * (A j).kraus r⟩
    have he (j) (R : Matrix F F ℂ) :
        (B j).apply R = V j * (A j).apply R * (V j)ᴴ := by
      simp only [B, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul,
        Matrix.mul_assoc]
    refine ⟨J,inst,B,?_,?_⟩
    · refine Eq.trans ?_ ha
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold B CPMap.krausSum
      exact Finset.sum_congr rfl fun r _ => by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V j)ᴴ, hv, Matrix.one_mul]
    intro t
    obtain ⟨M,hm,hs,hP,hQ⟩ := h t
    choose N hn sn en using fun j => risk_pad_measure (hv j) (Z t) (M j) (hm j) (hs j)
    have hl (R : Matrix F F ℂ) :
        (fun i => ∑ j, testRow (N j) ((B j).apply R) i) =
          fun i => ∑ j, testRow (M j) ((A j).apply R) i := by
      funext i
      exact Finset.sum_congr rfl fun j _ => by rw [he, en]
    exact ⟨N,hn,sn,(hl P).trans hP,(hl Q).trans hQ⟩
  · rintro ⟨J,inst,A,ha,h⟩
    exact ⟨J,inst,fun _ => d,A,fun _ => le_rfl,ha,h⟩

end QuantumCommon
