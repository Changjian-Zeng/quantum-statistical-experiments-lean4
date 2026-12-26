import AnyShift

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid JointLift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {s : ℝ}

theorem powSum_gauge {H : Sq D} (hp : H.PosSemidef) (hu : s < 1) :
    powSum s H = (gauge s H) ^ ((1-s)⁻¹) := by
  have p : 0 < (1-s)⁻¹ := inv_pos.mpr (sub_pos.mpr hu)
  change powSum s H = ((powSum s H) ^ ((1:ℝ) / ((1-s)⁻¹))) ^ ((1-s)⁻¹)
  rw [← Real.rpow_mul (powSum_nonneg hp s), div_mul_cancel₀ _ p.ne', Real.rpow_one]

theorem gram_power {A B H : Sq D} (hu : s < 1) (hg : Aᴴ * A = Bᴴ * B)
    (hp : H.PosSemidef) : powSum s (A * H * Aᴴ) = powSum s (B * H * Bᴴ) := by
  let R := CFC.sqrt H
  have hr : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).1
  have e : R * R = H := CFC.sqrt_mul_sqrt_self H hp.nonneg
  have f (U : Sq D) : gauge s (U * H * Uᴴ) = gauge s (R * (Uᴴ * U) * R) := by
    have u : (U*R) * (U*R)ᴴ = U * H * Uᴴ := by
      rw [conjTranspose_mul, hr, ← Matrix.mul_assoc, Matrix.mul_assoc U R R, e]
    rw [← u, gauge_gram hu, conjTranspose_mul, hr]
    simp only [Matrix.mul_assoc]
  rw [powSum_gauge (hp.mul_mul_conjTranspose_same A) hu,
    powSum_gauge (hp.mul_mul_conjTranspose_same B) hu, f A, f B, hg]

theorem gram_stat {K X Y : Sq D} {s : ℝ} (hu : s < 1) (hg : (Y*K)ᴴ*(Y*K) = Xᴴ*X)
    {T : Sq (I × D)} (ht : T.PosSemidef) :
    statistic s Y (((1:Sq I) ⊗ₖ K) * T * ((1:Sq I) ⊗ₖ K)ᴴ) = statistic s X T := by
  let A := (1:Sq I) ⊗ₖ Y
  let B := (1:Sq I) ⊗ₖ K
  let C := (1:Sq I) ⊗ₖ X
  have k : (A * B)ᴴ * (A * B) = Cᴴ * C := by
    dsimp only [A,B,C]
    rw [← mul_kronecker_mul, Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hg, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  change powSum s (A * (B*T*Bᴴ) * Aᴴ) = powSum s (C * T * Cᴴ)
  rw [← gram_power hu k ht, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rest_stat {X : Sq D} (hx : X.PosDef) (L : Sq D) {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Sq (I × D)),
      T.PosSemidef → statistic s (1:Sq D) (((1:Sq I) ⊗ₖ L)*T*((1:Sq I) ⊗ₖ L)ᴴ)
        ≤ c * statistic s X T := by
  let K : Sq D := L * ↑(hx.isUnit.unit⁻¹)
  have e : K * X = L := by
    dsimp only [K]
    rw [Matrix.mul_assoc, show (↑(hx.isUnit.unit⁻¹) : Sq D) * X = 1 from hx.isUnit.unit.inv_mul,
      Matrix.mul_one]
  obtain ⟨c,hc,k⟩ := amp_dominate K
  refine ⟨c ^ ((1-s)⁻¹), Real.rpow_pos_of_pos hc _, ?_⟩
  intro I _ _ T ht
  let A := (1:Sq I) ⊗ₖ K
  let B := (1:Sq I) ⊗ₖ X
  have f : A * B = (1:Sq I) ⊗ₖ L := by
    rw [← mul_kronecker_mul, Matrix.one_mul, e]
  have tp := ht.mul_mul_conjTranspose_same B
  have gp := tp.mul_mul_conjTranspose_same A
  have g : gauge s (A * (B*T*Bᴴ) * Aᴴ) ≤ c * gauge s (B*T*Bᴴ) :=
    positive_sandwich hs hu tp hc.le (k I)
  have h := Real.rpow_le_rpow (gauge_nonneg gp s) g (inv_nonneg.mpr (sub_pos.mpr hu).le)
  rw [Real.mul_rpow hc.le (gauge_nonneg tp _), ← powSum_gauge gp hu, ← powSum_gauge tp hu] at h
  rw [statistic, statistic, one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    ← f, conjTranspose_mul]
  simpa only [B, Matrix.mul_assoc] using h

end SingleSign

#print axioms SingleSign.powSum_gauge
#print axioms SingleSign.gram_power
#print axioms SingleSign.gram_stat
#print axioms SingleSign.rest_stat
