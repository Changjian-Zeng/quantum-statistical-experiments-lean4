import QuantumCommon.JdPositiveStep

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I] {H V U P : Sq I} {b c : ℝ}

theorem jdPositive_zero (he : P*P = P) (hs : JdSector P U b) :
    (U-(b:ℂ) • P)*P = 0 := by
  rw [Matrix.sub_mul, Matrix.smul_mul, he, hs.1, sub_self]

theorem jdPositive_other (hp : P.IsHermitian) (he : P*P = P) (hs : JdSector P U b) :
    P*(U-(b:ℂ) • P) = 0 := by
  have h := congrArg Matrix.conjTranspose (jdPositive_zero he hs)
  rwa [conjTranspose_mul, hp.eq, (Matrix.nonneg_iff_posSemidef.mp hs.2.1).isHermitian.eq,
    conjTranspose_zero] at h

theorem jdPositive_sandwich (hp : P.IsHermitian) (he : P*P = P)
    (hs : JdSector P U b) (ht : JdSector P V c) :
    JdSector P (U*V*U) (b*c*b) := by
  let A := U-(b:ℂ) • P
  let D := V-(c:ℂ) • P
  have ha : A*P = 0 := jdPositive_zero he hs
  have hd : D*P = 0 := jdPositive_zero he ht
  have hah : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp hs.2.1).isHermitian.eq
  have hu : U*V*U = A*D*A + ((b*c*b:ℝ):ℂ) • P := by
    have e := jdPositive_mul A D (b:ℂ) (c:ℂ) he ha (jdPositive_other hp he ht)
    have f := jdPositive_mul (A*D) A ((b:ℂ)*(c:ℂ)) (b:ℂ) he
      (by rw [Matrix.mul_assoc,hd,Matrix.mul_zero]) (jdPositive_other hp he hs)
    rw [← e, show A + (b:ℂ) • P = U from sub_add_cancel _ _,
      show D + (c:ℂ) • P = V from sub_add_cancel _ _] at f
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    exact f
  rw [hu]
  apply jdPositive_sector he
  · rw [Matrix.mul_assoc,ha,Matrix.mul_zero]
  · have h := ((Matrix.nonneg_iff_posSemidef.mp ht.2.1).mul_mul_conjTranspose_same A).nonneg
    rwa [hah] at h
  · have h1 : 1-P ≤ 1 := sub_le_self _ (jdPositive_proj hp he).1
    have hh := (Matrix.le_iff.mp (ht.2.2.trans h1)).mul_mul_conjTranspose_same A
    rw [hah, Matrix.mul_sub A 1 D, Matrix.mul_one, Matrix.sub_mul A (A*D) A] at hh
    exact (Matrix.le_iff.mpr hh).trans
      ((jdPositive_effect hs.2.1 (hs.2.2.trans h1)).trans hs.2.2)

theorem jdPositive_pow (hp : P.IsHermitian) (he : P*P = P)
    (hs : JdSector P U b) (d : ℕ) :
    JdSector P (U^d) (b^d) := by
  have aux (n : ℕ) : JdSector P (U^n) (b^n) ∧ JdSector P (U^(n+1)) (b^(n+1)) := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one]
      refine ⟨?_,hs⟩
      unfold JdSector
      rw [Matrix.one_mul, Complex.ofReal_one, one_smul]
      exact ⟨rfl,sub_nonneg.mpr (jdPositive_proj hp he).2, le_rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [pow_succ U, pow_succ' U, pow_succ b, pow_succ' b]
      exact jdPositive_sandwich hp he hs ih.1
  exact (aux d).1

end QuantumCommon
