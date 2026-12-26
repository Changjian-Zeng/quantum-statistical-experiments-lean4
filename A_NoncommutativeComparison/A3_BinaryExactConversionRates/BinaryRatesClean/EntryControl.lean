import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon
open scoped MatrixOrder ComplexOrder

theorem entry_control {D : Type} [Fintype D] [DecidableEq D] {A : Sq D} {K : ℝ}
    (p : A.PosSemidef) (h : A ≤ K • (1 : Sq D)) (i j : D) : ‖A i j‖ ≤ K := by
  have d (k : D) : (A k k).re ≤ K := by
    have a : 0 ≤ (K • (1 : Sq D) - A) k k := (Matrix.le_iff.mp h).diag_nonneg
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, ← Complex.coe_smul,
      smul_eq_mul, mul_one] at a
    simpa only [Complex.ofReal_re] using (Complex.le_def.mp (sub_nonneg.mp a)).1
  have l (k : D) : 0 ≤ (A k k).re := (Complex.nonneg_iff.mp p.diag_nonneg).1
  have pos := (l i).trans (d i)
  let R := CFC.sqrt A
  have root : Rᴴ * R = A := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ p.nonneg
  let v (k : D) := fun u => R u k
  have e (k l : D) : star (v k) ⬝ᵥ v l = A k l := by
    change (Rᴴ * R) k l = _
    rw [root]
  have q := pow_le_pow_left₀ (norm_nonneg _) (jdGram_cauchy (v i) (v j)) 2
  rw [mul_pow, ← jdGram_size_sq, ← jdGram_size_sq, e, e, e] at q
  nlinarith only [q, mul_le_mul (d i) (d j) (l j) pos, pos]

end CircleLimits

#print axioms CircleLimits.entry_control
