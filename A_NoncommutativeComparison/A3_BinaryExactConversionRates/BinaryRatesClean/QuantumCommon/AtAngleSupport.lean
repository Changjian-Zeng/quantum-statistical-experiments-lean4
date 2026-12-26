import QuantumCommon.AtAngleSpec
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [Fintype α] {M : Sq I} {v : α → ℝ} {E : α → Sq I}

theorem AtSpectrum.sumH (h : AtSpectrum M v E) : (∑ i, E i).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [conjTranspose_sum, (h.herm _).eq]

theorem AtSpectrum.hit (h : AtSpectrum M v E) (j : α) : (∑ i, E i) * E j = E j := by
  classical
  rw [Matrix.sum_mul, Finset.sum_eq_single j, h.idem]
  · exact fun i _ he => h.orth i j he
  · simp

theorem AtSpectrum.sum2 (h : AtSpectrum M v E) : (∑ i, E i) * (∑ i, E i) = ∑ i, E i := by
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h.hit i)

theorem AtSpectrum.le_sum (h : AtSpectrum M v E) (i : α) : E i ≤ ∑ j, E j :=
  atAngle_proj_le h.sumH h.sum2 (h.herm i) (h.idem i) (h.hit i)

theorem AtSpectrum.weight_le (h : AtSpectrum M v E) (i : α) : (v i:ℂ) • E i ≤ M := by
  rw [← h.expand]
  exact Finset.single_le_sum (fun j _ => ((atAngle_proj_pos (h.herm j) (h.idem j)).smul
    (show 0 ≤ (v j:ℂ) by exact_mod_cast (h.pos j).le)).nonneg) (Finset.mem_univ i)

theorem atAngle_pqp {P Q : Sq I} (hp : P.IsHermitian) (hq : Q.IsHermitian) (he : Q*Q=Q) :
    (P*Q*P).PosSemidef := by
  simpa only [hp.eq] using (atAngle_proj_pos hq he).conjTranspose_mul_mul_same P

end QuantumCommon
