import SplitAction

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I D O F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]

omit [Fintype O] [DecidableEq O] [DecidableEq D] [DecidableEq F] in
theorem split_kraus (K : Matrix (O ⊕ F) (D ⊕ F) ℂ) (X : Sq D) (Z : Sq F) :
    (K * fromBlocks X 0 0 Z * Kᴴ).toBlocks₁₁ =
      K.toBlocks₁₁ * X * K.toBlocks₁₁ᴴ + K.toBlocks₁₂ * Z * K.toBlocks₁₂ᴴ ∧
    (K * fromBlocks X 0 0 Z * Kᴴ).toBlocks₂₂ =
      K.toBlocks₂₁ * X * K.toBlocks₂₁ᴴ + K.toBlocks₂₂ * Z * K.toBlocks₂₂ᴴ := by
  rw [← Matrix.fromBlocks_toBlocks K]
  simp [fromBlocks_conjTranspose,fromBlocks_multiply]

omit [DecidableEq D] [DecidableEq F] in
theorem split_trace (Y : Sq (D ⊕ F)) :
    Y.trace = Y.toBlocks₁₁.trace + Y.toBlocks₂₂.trace := by
  rw [Matrix.trace,Fintype.sum_sum_type]
  rfl

variable (Φ : CPTPMap (D ⊕ F) (O ⊕ F))

theorem split_action (X : Sq D) (Z : Sq F) :
    (Φ.apply (fromBlocks X 0 0 Z)).toBlocks₁₁ = (splitL Φ).apply X + (splitU Φ).apply Z ∧
    (Φ.apply (fromBlocks X 0 0 Z)).toBlocks₂₂ = (splitR Φ).apply X + (splitV Φ).apply Z := by
  constructor
  · ext a b : 1
    change Φ.apply (fromBlocks X 0 0 Z) (.inl a) (.inl b) = _
    simp only [splitL,splitU,CPTPMap.apply,CPMap.apply,Matrix.add_apply,Matrix.sum_apply]
    erw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun M => M a b) (split_kraus (Φ.kraus k) X Z).1
  · ext a b : 1
    change Φ.apply (fromBlocks X 0 0 Z) (.inr a) (.inr b) = _
    simp only [splitR,splitV,CPTPMap.apply,CPMap.apply,Matrix.add_apply,Matrix.sum_apply]
    erw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun M => M a b) (split_kraus (Φ.kraus k) X Z).2

theorem split_trace_left (X : Sq D) :
    ((splitL Φ).apply X).trace + ((splitR Φ).apply X).trace = X.trace := by
  obtain ⟨a,b⟩ := split_action Φ X 0
  have h := Φ.apply_trace (fromBlocks X 0 0 (0 : Sq F))
  rw [split_trace,a,b,split_trace] at h
  simpa [CPMap.apply_zero] using h

theorem split_trace_right (Z : Sq F) :
    ((splitU Φ).apply Z).trace + ((splitV Φ).apply Z).trace = Z.trace := by
  obtain ⟨a,b⟩ := split_action Φ 0 Z
  have h := Φ.apply_trace (fromBlocks (0 : Sq D) 0 0 Z)
  rw [split_trace,a,b,split_trace] at h
  simpa [CPMap.apply_zero] using h

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
theorem split_input (X : Sq (I × D)) (Z : Sq (I × F)) (i j : I) :
    let e := Equiv.prodSumDistrib I D F
    ((fromBlocks X 0 0 Z).submatrix e e).submatrix (Prod.mk i) (Prod.mk j) =
      fromBlocks (X.submatrix (Prod.mk i) (Prod.mk j)) 0 0
        (Z.submatrix (Prod.mk i) (Prod.mk j)) := by
  ext (a|a) (b|b) : 1 <;> rfl

theorem split_amp (X : Sq (I × D)) (Z : Sq (I × F)) :
    let e := Equiv.prodSumDistrib I D F
    let f := (Equiv.prodSumDistrib I O F).symm
    let Y := ((amp I Φ).apply ((fromBlocks X 0 0 Z).submatrix e e)).submatrix f f
    Y.toBlocks₁₁ = (liftCP I (splitL Φ)).apply X + (liftCP I (splitU Φ)).apply Z ∧
    Y.toBlocks₂₂ = (liftCP I (splitR Φ)).apply X + (liftCP I (splitV Φ)).apply Z := by
  intro e f Y
  constructor
  · ext ⟨i,a⟩ ⟨j,b⟩ : 1
    change (amp I Φ).apply ((fromBlocks X 0 0 Z).submatrix e e) (i,.inl a) (j,.inl b) = _
    rw [amp_apply,split_input,Matrix.add_apply,liftCP_apply,liftCP_apply]
    exact congrArg (fun M => M a b) (split_action Φ (X.submatrix (Prod.mk i) (Prod.mk j))
      (Z.submatrix (Prod.mk i) (Prod.mk j))).1
  · ext ⟨i,a⟩ ⟨j,b⟩ : 1
    change (amp I Φ).apply ((fromBlocks X 0 0 Z).submatrix e e) (i,.inr a) (j,.inr b) = _
    rw [amp_apply,split_input,Matrix.add_apply,liftCP_apply,liftCP_apply]
    exact congrArg (fun M => M a b) (split_action Φ (X.submatrix (Prod.mk i) (Prod.mk j))
      (Z.submatrix (Prod.mk i) (Prod.mk j))).2

end JointLift

#print axioms JointLift.split_kraus
#print axioms JointLift.split_trace
#print axioms JointLift.split_action
#print axioms JointLift.split_trace_left
#print axioms JointLift.split_trace_right
#print axioms JointLift.split_input
#print axioms JointLift.split_amp
