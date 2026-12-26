import QuantumCommon.AtAngleTags
import QuantumCommon.AtForwardCard
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

omit [Fintype I] [DecidableEq I] in
theorem atAngle_tensor_nonzero {A : Sq I} (ha : A ≠ 0) (n : ℕ) :
    tensorPowerMat A n ≠ 0 := by
  intro e
  apply ha
  ext i j : 1
  by_contra h
  have hi : A i j ≠ 0 := h
  have he := congrArg (fun M : Sq (Fin n → I) => M (fun _ => i) (fun _ => j)) e
  simp only [tensorPowerMat_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Matrix.zero_apply] at he
  exact pow_ne_zero n hi he

omit [DecidableEq I] in
theorem atAngle_tensor_pair (hne : Z 0 * Z 1 ≠ 0) (n : ℕ) :
    fcBlock Z n 0 * fcBlock Z n 1 ≠ 0 := by
  rw [fcBlock, fcBlock, tensorPowerMat_mul]
  exact atAngle_tensor_nonzero hne n

theorem atAngle_tensor_tags (hZ : ∀ i, IsQuantumState (Z i)) (hne : Z 0 * Z 1 ≠ 0)
    (n : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (s : Fin 2 → Sq (Fin n → I))
      (P : Fin 2 → D → Sq (Fin n → I)) (E : D → Sq (Fin n → I))
      (v : Fin 2 → D → ℝ) (c : D → ℝ),
      AtAngleTags (fcBlock Z n) s P E v c ∧
        Fintype.card D ≤ ((n+1)^(Fintype.card I ^ 2))^3 := by
  refine atAngle_tags_bound (fcBlock_state hZ n) (atAngle_tensor_pair hne n)
    (fun M => M ∈ arcOrbit I n) _ (fun _ => arcOrbit_tensor _ _)
    (fun _ _ hp hq => (arcOrbit I n).mul_mem ((arcOrbit I n).mul_mem hp hq) hp) ?_
  intro M hm hpos
  obtain ⟨α,a,v,E,h⟩ := atAngle_spectrum hpos
  exact ⟨α,a,v,E,h,atForward_card hm h,h.mem hm⟩

end QuantumCommon
