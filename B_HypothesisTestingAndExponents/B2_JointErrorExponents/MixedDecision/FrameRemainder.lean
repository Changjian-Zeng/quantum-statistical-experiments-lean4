import ResidualWeights

noncomputable section
namespace MultipleDecisions
open Matrix Real
open scoped MatrixOrder ComplexOrder

variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K] {A T P : Matrix H H ℂ} {a : ℝ}

theorem ResidualBasis.cross_zero (r : ResidualBasis J K A T P a) : r.commonᴴ * r.rest = 0 := by
  have h : r.commonᴴ * P = r.commonᴴ := by
    exact (congrArg (r.commonᴴ * ·) r.common_range.symm).trans (by rw [← Matrix.mul_assoc,r.common_iso,Matrix.one_mul])
  have k : (T-P) * r.rest = r.rest := by
    rw [← r.rest_range,Matrix.mul_assoc,r.rest_iso,Matrix.mul_one]
  calc
    _ = (r.commonᴴ * P) * ((T-P) * r.rest) := by rw [h,k]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc r.commonᴴ P,r.split.split.2.2.2,
      Matrix.mul_zero,Matrix.zero_mul]

theorem ResidualBasis.full_iso (r : ResidualBasis J K A T P a) :
    (residualCat r.common r.rest)ᴴ * residualCat r.common r.rest = 1 := by
  have q := congrArg Matrix.conjTranspose r.cross_zero
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at q
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (r.commonᴴ * r.common) i j = _
      rw [r.common_iso]
      simp [Matrix.one_apply]
    | inr j =>
      change (r.commonᴴ * r.rest) i j = _
      rw [r.cross_zero]
      simp
  | inr i =>
    cases j with
    | inl j =>
      change (r.restᴴ * r.common) i j = _
      rw [q]
      simp
    | inr j =>
      change (r.restᴴ * r.rest) i j = _
      rw [r.rest_iso]
      simp [Matrix.one_apply]

theorem ResidualBasis.full_range (r : ResidualBasis J K A T P a) :
    residualCat r.common r.rest * (residualCat r.common r.rest)ᴴ = T := by
  have eq : T = r.common * r.commonᴴ + r.rest * r.restᴴ := by
    rw [r.common_range,r.rest_range,add_sub_cancel]
  refine Eq.trans ?_ eq.symm
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,residualCat]

theorem ResidualBasis.full_spec (r : ResidualBasis J K A T P a) :
    A * residualCat r.common r.rest =
      residualCat r.common r.rest * diagonal (fun i => ((Sum.elim r.x r.u i : ℝ) : ℂ)) := by
  ext i j
  rw [mul_diagonal]
  cases j with
  | inl j =>
    change (A * r.common) i j = r.common i j * (r.x j : ℂ)
    rw [r.common_spec,mul_diagonal]
  | inr j =>
    change (A * r.rest) i j = r.rest i j * (r.u j : ℂ)
    rw [r.rest_spec,mul_diagonal]

theorem residual_harmonic_family {D : Type} {C R : D → Type}
    [∀ i, Fintype (C i)] [∀ i, Fintype (R i)] [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (R i)]
    {A T P : D → Matrix H H ℂ} {a : D → ℝ}
    (rows : ∀ i, ResidualBasis (C i) (R i) (A i) (T i) (P i) (a i)) :
    ∀ i j, 0 ≤ residualLoss residualHarmonic (rows i) (rows j) ∧
      residualLoss residualHarmonic (rows i) (rows j) ≤
        a i * (P i * T j).trace.re + a j * (T i * P j).trace.re :=
  fun i j => residual_loss_bound residual_harmonic_bound (rows i) (rows j)

variable {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
  {B S Q : Matrix H H ℂ} {b : ℝ}

theorem residual_harmonic_overlap (r : ResidualBasis J K A T P a)
    (s : ResidualBasis L M B S Q b) :
    residualLoss residualHarmonic r s ≤
      (a+b) * (∑ i, ∑ j, ‖(T*S) i j‖ ^ 2) := by
  apply (residual_loss_bound residual_harmonic_bound r s).2.trans
  rw [← r.split.retained.cross s.split.retained,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (residual_subspace_cross r.split s.split.retained).1 r.cap_nonneg) ?_
  rw [trace_mul_comm T Q,trace_mul_comm T S]
  exact mul_le_mul_of_nonneg_left (residual_subspace_cross s.split r.split.retained).1
    s.cap_nonneg

theorem residual_basis_orthogonal (r : ResidualBasis J K A T P a)
    (s : ResidualBasis L M B S Q b) (h : (T-P) * (S-Q) = 0) : r.restᴴ * s.rest = 0 := by
  have x : r.restᴴ * (T-P) = r.restᴴ := by
    rw [← r.rest_range,← Matrix.mul_assoc,r.rest_iso,Matrix.one_mul]
  have y : (S-Q) * s.rest = s.rest := by
    rw [← s.rest_range,Matrix.mul_assoc,s.rest_iso,Matrix.mul_one]
  calc
    _ = r.restᴴ * (T-P) * ((S-Q) * s.rest) := by rw [x,y]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc r.restᴴ (T-P),h,
      Matrix.mul_zero,Matrix.zero_mul]

variable {I : Type} {F : I → Type} [DecidableEq H] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {U : ∀ i, Matrix H (F i) ℂ}

theorem common_remainder (ht : FrameProjection T) (comm : Commute T A)
    (B : I → Matrix H H ℂ) (hb : ∀ i, frameBlock U i = T * B i)
    (hu : ∀ i, (U i)ᴴ * U i = 1) (ha : A.PosSemidef) (hn : 0 ≤ a)
    (d : ∀ i, F i → ℝ) (hd : ∀ i j, d i j ≤ a)
    (hv : ∀ i, A * U i = U i * diagonal (fun j => (d i j : ℂ))) :
    ∃ P : Matrix H H ℂ, FrameSpan (joinFrame U) P ∧ FrameResidual T P ∧
      FrameProjection (T-P) ∧ Commute P A ∧ Commute (T-P) A ∧
      (a • (1:Matrix H H ℂ) - P*A*P).PosSemidef ∧
      (∀ i, (T-P) * frameBlock U i = 0 ∧ frameBlock U i * (T-P) = 0) ∧
      (∑ i, ∑ j, ‖(P - ∑ k, frameBlock U k) i j‖^2) ≤ blockCross U ∧
      ∀ E : Matrix H H ℂ, E.PosSemidef → (1-E).PosSemidef →
        ‖(E * (A * T - (A * (T-P) + ∑ i, A * frameBlock U i))).trace‖ ≤
          a * √(Fintype.card H : ℝ) * √(blockCross U) := by
  obtain ⟨P,h,red,cap,err,allE⟩ := common_frame hu ha hn d hd hv
  have r := frame_residual_products h ht B hb
  refine ⟨P,h,r,r.projection,red,residual_reduces comm red,cap,r.annihilates h,err,?_⟩
  intro E he e
  rw [Matrix.mul_sub A,sub_add_eq_sub_sub,sub_sub_cancel]
  exact allE E he e

end MultipleDecisions
