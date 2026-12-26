import RetainedPower
import SchattenCycle
import TraceDimension

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory ZeroInterDuality
open scoped ComplexOrder MatrixOrder
variable {d : ℕ} {A B U V : Mat (Fin d)}

theorem raised_positive (h : A.IsHermitian) (s : ℝ) :
    (matPosRpow A s).PosSemidef := by
  rw [matPosRpow,dite_eq_left h]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  split
  next hp => exact Real.rpow_nonneg hp.le _
  exact le_rfl

theorem trace_power_pair (ha : A.IsHermitian) (hb : B.IsHermitian) (s : ℝ) :
    (matPosRpow A (s/2) * matPosRpow B ((1-s)/2)).trace.re^2 ≤
      (d:ℝ) * squarePower A B s := by
  have e := ov_dimension (isPSD_matPosRpow ha (s/4)).1
    (isPSD_matPosRpow hb ((1-s)/2)).1
  rw [matPosRpow_mul_matPosRpow ha,show s/4+s/4=s/2 by ring,Fintype.card_fin] at e
  exact e

theorem trace_sandwich_bound {a b : ℝ} (hu : U.PosSemidef) (_hv : V.PosSemidef)
    (hb : B.PosSemidef) (ha : 0 ≤ a)
    (h : (A - (a:ℂ) • U).PosSemidef) (k : (B - (b:ℂ) • V).PosSemidef) :
    a*b*(U*V).trace.re ≤ (A*B).trace.re := by
  have h1 := (Complex.nonneg_iff.mp (positive_trace_product h hb).1).1
  have h2 := (Complex.nonneg_iff.mp (positive_trace_product hu k).1).1
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul] at h1
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul] at h2
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp h2) ha).trans (sub_nonneg.mp h1)

variable {I : Type} [Fintype I] [LinearOrder I]
    {X : I → Mat (Fin d)} (hx : ∀ i, IsQuantumState (X i)) (w : I → ℝ)

theorem retained_pair_bound {t a W s : ℝ} (ha : 0 < a) (hw : 0 < W)
    (hb : W * a ≤ t) (hs : 0 < s) (hr : s < 1) (i j : I) (hi : w i ≤ W) (hj : w j ≤ W) :
    a * (retainedProjector hx w t i * retainedProjector hx w t j).trace.re ^ 2 ≤
      (d:ℝ) * squarePower (X i) (X j) s := by
  have le := trace_sandwich_bound (retained_positive hx w t i)
    (retained_positive hx w t j) (raised_positive (hx j).1.isHermitian ((1-s)/2))
    (Real.rpow_nonneg ha.le (s/2))
    (retained_dominated hx w ha hw hb (by positivity) i hi)
    (retained_dominated hx w ha hw hb (by linarith) j hj)
  have pos := (Complex.nonneg_iff.mp (positive_trace_product
    (retained_positive hx w t i) (retained_positive hx w t j)).1).1
  rw [← Real.rpow_add ha,show s/2+(1-s)/2=1/2 by ring,← Real.sqrt_eq_rpow] at le
  have q := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) pos) le 2
  rw [mul_pow,Real.sq_sqrt ha.le] at q
  exact q.trans (trace_power_pair (hx i).1.isHermitian (hx j).1.isHermitian s)

end MultipleDecisions
