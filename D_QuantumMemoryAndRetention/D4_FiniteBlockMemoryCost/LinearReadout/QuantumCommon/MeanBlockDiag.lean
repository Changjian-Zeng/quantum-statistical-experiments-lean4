import QuantumCommon.MeanBasic
import Diag

/-! Exact congruence coordinates, including zero singular values.
Inversion of a zero coordinate is interpreted as zero. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder
set_option maxHeartbeats 1300000

theorem mean_block_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edgeSeg a b (1/2) = √a * √b := by
  rcases ha.eq_or_lt with h|h
  · simp [edgeSeg,← h]
  rcases hb.eq_or_lt with g|g
  · simp [edgeSeg,← g]
  have he : Real.exp (1/2 * Real.log (b/a)) = √(b/a) := by
    have hs : (Real.exp (1/2 * Real.log (b/a)))^2 = b/a := by
      rw [sq,← Real.exp_add,show 1/2 * Real.log (b/a) + 1/2 * Real.log (b/a) =
        Real.log (b/a) by ring,Real.exp_log (div_pos g h)]
    exact (Real.sqrt_sq (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt hs)
  rw [edgeSeg,ite_eq_left ⟨h,g⟩,he,Real.sqrt_div g.le]
  have hp := Real.sqrt_pos.mpr h
  rw [← Real.sq_sqrt h.le, Real.sqrt_sq hp.le]
  field_simp

variable {I : Type} [Fintype I] [DecidableEq I] {a b : I → ℝ}

omit [Fintype I] in
theorem mean_block_diag_psd {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : (realDiag f).PosSemidef :=
  PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩

theorem mean_block_coords (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let R := realDiag (fun i => √(a i))
    let S := realDiag (fun i => (√(a i))⁻¹)
    let P := realDiag (fun i => √(a i) * (√(a i))⁻¹)
    let D := realDiag (fun i => (√(a i))⁻¹ * √(b i))
    R.IsHermitian ∧ S.IsHermitian ∧ D.PosSemidef ∧
      R*S=P ∧ S*R=P ∧ S*P=S ∧ S*realDiag a*S=P ∧ S*realDiag b*S=D*D ∧
      R*D*R=realDiag (fun i => edgeSeg (a i) (b i) (1/2)) := by
  intro R S P D
  refine ⟨(mean_block_diag_psd (fun i => Real.sqrt_nonneg (a i))).1,
    (mean_block_diag_psd (fun i => inv_nonneg.mpr (Real.sqrt_nonneg (a i)))).1,
    mean_block_diag_psd (fun i => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (a i)))
      (Real.sqrt_nonneg (b i))), realDiag_mul _ _,?_,?_,?_,?_,?_⟩
  · unfold S R P
    rw [realDiag_mul]
    exact congrArg realDiag (funext fun i => mul_comm _ _)
  · unfold S P
    rw [realDiag_mul]
    refine congrArg realDiag (funext fun i => ?_)
    rcases (ha i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hi).ne',mul_one]
  · unfold S P
    rw [realDiag_mul,realDiag_mul]
    refine congrArg realDiag (funext fun i => ?_)
    rcases (ha i).eq_or_lt with hi|hi
    · simp [← hi]
    have h := (Real.sqrt_pos.mpr hi).ne'
    rw [← Real.sq_sqrt hi.le,Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
  · unfold S D
    rw [realDiag_mul,realDiag_mul,realDiag_mul]
    refine congrArg realDiag (funext fun i => ?_)
    rw [← Real.sq_sqrt (hb i),Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  · unfold R D
    rw [realDiag_mul,realDiag_mul]
    refine congrArg realDiag (funext fun i => ?_)
    rw [mean_block_half (ha i) (hb i)]
    rcases (ha i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hi).ne',mul_comm]

end QuantumCommon
