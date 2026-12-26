import QuantumCommon.AtAngleOrder
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [Fintype α]

structure AtSpectrum (M : Sq I) (v : α → ℝ) (E : α → Sq I) : Prop where
  pos : ∀ i, 0 < v i
  inj : Function.Injective v
  herm : ∀ i, (E i).IsHermitian
  idem : ∀ i, E i * E i = E i
  ne : ∀ i, E i ≠ 0
  orth : ∀ i j, i ≠ j → E i * E j = 0
  expand : (∑ i, (v i:ℂ) • E i) = M

variable {M P Q : Sq I} {v : α → ℝ} {E : α → Sq I}

theorem AtSpectrum.eig (h : AtSpectrum M v E) (i : α) : M * E i = (v i:ℂ) • E i := by
  classical
  rw [← h.expand, Matrix.sum_mul, Finset.sum_eq_single i, Matrix.smul_mul, h.idem]
  · intro j _ he
    rw [Matrix.smul_mul, h.orth j i he, smul_zero]
  · simp

theorem AtSpectrum.eigR (h : AtSpectrum M v E) (i : α) : E i * M = (v i:ℂ) • E i := by
  classical
  rw [← h.expand, Matrix.mul_sum, Finset.sum_eq_single i, Matrix.mul_smul, h.idem]
  · intro j _ he
    rw [Matrix.mul_smul, h.orth i j (Ne.symm he), smul_zero]
  · simp

theorem AtSpectrum.support (h : AtSpectrum M v E) : (∑ i, E i) * M = M := by
  simp only [Matrix.sum_mul, h.eigR, h.expand]

theorem AtSpectrum.angle (h : AtSpectrum (P*Q*P) v E)
    (hp : P.IsHermitian) (hp2 : P*P=P) (hq : Q.IsHermitian) (hq2 : Q*Q=Q)
    (i : α) : AtAngle P Q (E i) (Real.sqrt (v i)) := by
  refine ⟨hp,hp2,hq,hq2,h.herm i,h.idem i,h.ne i,Real.sqrt_pos.mpr (h.pos i),?_⟩
  rw [Real.sq_sqrt (h.pos i).le, h.eig]

theorem atAngle_cancel {A S : Sq I} (he : S * (A*Aᴴ) = A*Aᴴ) : S*A = A := by
  have hz : (S*A-A)*Aᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, he, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hz,
    Matrix.zero_mul, sub_self, trace_zero]

theorem AtSpectrum.sumU (h : AtSpectrum (P*Q*P) v E)
    (hp : P.IsHermitian) (hp2 : P*P=P) (hq : Q.IsHermitian) (hq2 : Q*Q=Q) :
    (∑ i, (Real.sqrt (v i):ℂ) • atAngleU (E i) Q (Real.sqrt (v i))) = P*Q := by
  have e (i) : (Real.sqrt (v i):ℂ) • atAngleU (E i) Q (Real.sqrt (v i)) = E i * (P*Q) := by
    have hi := h.angle hp hp2 hq hq2 i
    rw [atAngleU, smul_inv_smul₀ (show (Real.sqrt (v i):ℂ) ≠ 0 by exact_mod_cast hi.pos.ne'),
      ← Matrix.mul_assoc, hi.EP]
  simp only [e, ← Matrix.sum_mul]
  apply atAngle_cancel
  rw [conjTranspose_mul, hp.eq, hq.eq, ← Matrix.mul_assoc (P*Q) Q P, Matrix.mul_assoc P Q Q, hq2]
  exact h.support

theorem AtSpectrum.orthF (h : AtSpectrum (P*Q*P) v E)
    (hp : P.IsHermitian) (hp2 : P*P=P) (hq : Q.IsHermitian) (hq2 : Q*Q=Q)
    (i j : α) (he : i ≠ j) :
    atAngleF (E i) Q (Real.sqrt (v i)) * atAngleF (E j) Q (Real.sqrt (v j)) = 0 := by
  have hi := h.angle hp hp2 hq hq2 i
  have hj := h.angle hp hp2 hq hq2 j
  have e : E i * Q * E j = 0 := by
    have hv := congrArg (E i * ·) (h.eig j)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi.EP,
      Matrix.mul_assoc _ P (E j), hj.PE, Matrix.mul_smul, h.orth i j he, smul_zero] at hv
    exact hv
  have hz : atAngleU (E i) Q (Real.sqrt (v i)) *
      (atAngleU (E j) Q (Real.sqrt (v j)))ᴴ = 0 := by
    rw [hj.adj, atAngleU, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q Q, hq2, e, smul_zero, smul_zero]
  rw [atAngleF, atAngleF, ← Matrix.mul_assoc, Matrix.mul_assoc (atAngleU _ _ _)ᴴ,
    hz, Matrix.mul_zero, Matrix.zero_mul]

end QuantumCommon
