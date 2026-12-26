import QuantumCommon.JdPositive

/-! The shifted square keeps the private part in the complementary effect interval. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000
variable {I : Type} [Fintype I] [DecidableEq I] {H U P : Sq I} {b : ℝ}

/-- Joint control of the public eigenvalue and the private interval. -/
def JdSector (P U : Sq I) (b : ℝ) : Prop :=
  U * P = (b:ℂ) • P ∧ 0 ≤ U - (b:ℂ) • P ∧ U - (b:ℂ) • P ≤ 1-P

theorem jdPositive_proj (hp : P.IsHermitian) (he : P*P = P) :
    0 ≤ P ∧ P ≤ 1 := by
  have hl := (posSemidef_conjTranspose_mul_self P).nonneg
  rw [hp.eq, he] at hl
  have hu := (posSemidef_conjTranspose_mul_self (1-P)).nonneg
  rw [conjTranspose_sub, conjTranspose_one, hp.eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, he, sub_self, sub_zero] at hu
  exact ⟨hl, sub_nonneg.mp hu⟩

theorem jdPositive_effect (hl : 0 ≤ H) (hu : H ≤ 1) : H*H ≤ H := by
  have h := Matrix.nonneg_iff_posSemidef.mp hl
  have k := Matrix.le_iff.mp hu
  have e := (k.mul_mul_conjTranspose_same H).add (h.mul_mul_conjTranspose_same (1-H))
  rw [h.isHermitian.eq, k.isHermitian.eq, show H * (1-H) * H + (1-H) * H * (1-H) =
    H - H*H by noncomm_ring] at e
  exact Matrix.le_iff.mpr e

theorem jdPositive_private (hp : P.IsHermitian) (he : P*P = P)
    (hz : H*P = 0) (hl : 0 ≤ H) (hu : H ≤ 1-P) :
    0 ≤ (H+H-(1-P))^2 ∧ (H+H-(1-P))^2 ≤ 1-P := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp hl).isHermitian.eq
  have hc := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul, hp.eq, hh, conjTranspose_zero] at hc
  have h := jdPositive_effect hl (hu.trans (sub_le_self _ (jdPositive_proj hp he).1))
  constructor
  · have hv := (posSemidef_conjTranspose_mul_self (H+H-(1-P))).nonneg
    rw [conjTranspose_sub, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
      hh, hp.eq, ← pow_two] at hv
    exact hv
  · apply sub_nonneg.mp
    have e : 1-P - (H+H-(1-P))^2 =
        (H-H*H + (H-H*H)) + (H-H*H + (H-H*H)) := by
      simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, he, hz, hc]
      abel
    rw [e]
    have g := sub_nonneg.mpr h
    exact add_nonneg (add_nonneg g g) (add_nonneg g g)

omit [DecidableEq I] in
theorem jdPositive_mul (A H : Sq I) (c d : ℂ) (he : P*P = P)
    (ha : A*P = 0) (hh : P*H = 0) :
    (A+c • P)*(H+d • P) = A*H + (c*d) • P := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul A, ha, smul_zero,
    add_zero, Matrix.smul_mul c P H, hh, smul_zero, zero_add, Matrix.smul_mul,
    Matrix.mul_smul, he, smul_smul]

theorem jdPositive_sector {A : Sq I} (he : P*P = P) (ha : A*P = 0)
    (hl : 0 ≤ A) (hu : A ≤ 1-P) :
    JdSector P (A+(b:ℂ) • P) b := by
  unfold JdSector
  rw [Matrix.add_mul, ha, zero_add, Matrix.smul_mul, he, add_sub_cancel_right]
  exact ⟨rfl,hl,hu⟩

theorem jdPositive_step (hp : P.IsHermitian) (he : P*P = P) (hs : JdSector P U b) :
    JdSector P ((U+U-1)^2) ((b+b-1)^2) := by
  let H := U - (b:ℂ) • P
  let A := H+H-(1-P)
  let c : ℂ := ((b+b-1:ℝ):ℂ)
  have hz : H*P = 0 := by
    rw [show H = U - (b:ℂ) • P from rfl, Matrix.sub_mul, Matrix.smul_mul, he, hs.1, sub_self]
  have ha : A*P = 0 := by
    simp [A, Matrix.sub_mul, Matrix.add_mul, hz, he]
  have hah : Aᴴ = A := by
    have hh : Hᴴ = H := (Matrix.nonneg_iff_posSemidef.mp hs.2.1).isHermitian.eq
    simp [A, hh, hp.eq]
  have hc := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul, hp.eq, hah, conjTranspose_zero] at hc
  have hu : U+U-1 = A + c • P := by
    unfold A H c
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, sub_smul,
      add_smul, one_smul]
    abel
  have hd : (U+U-1)^2 = A^2 + (((b+b-1)^2:ℝ):ℂ) • P := by
    rw [hu, Complex.ofReal_pow, pow_two A, pow_two c, pow_two (A + c • P)]
    exact jdPositive_mul A A c c he ha hc
  rw [hd]
  have hv := jdPositive_private hp he hz hs.2.1 hs.2.2
  exact jdPositive_sector he (by rw [pow_two, Matrix.mul_assoc, ha, Matrix.mul_zero]) hv.1 hv.2

theorem jdPositive_iter (hp : P.IsHermitian) (he : P*P = P)
    (hs : JdSector P U b) (n : ℕ) :
    JdSector P (jdPositive U n) (jdPeak b n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact jdPositive_step hp he ih

end QuantumCommon
