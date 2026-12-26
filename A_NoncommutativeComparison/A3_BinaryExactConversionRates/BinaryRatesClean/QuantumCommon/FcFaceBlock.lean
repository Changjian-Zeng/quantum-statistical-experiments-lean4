import QuantumCommon.FcFaceGap

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

variable {D k : ℕ} {K : ℝ}

def fcFaceRatio (D : ℕ) : ℚ := 1 - (D:ℚ)⁻¹

def fcFaceBlockNet (K : ℝ) (k D : ℕ) : Finset ℚ :=
  fcFaceGeoNet (fcFaceRatio D) (k*K) (k*K / D)

theorem fcFaceRatio_good (hD : 2 ≤ D) :
    0 < (fcFaceRatio D : ℝ) ∧ (fcFaceRatio D : ℝ) < 1 := by
  have h : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D from hD)
  unfold fcFaceRatio
  push_cast
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h),sub_lt_self _ (by positivity)⟩

theorem fcFaceBlockNet_good (K : ℝ) (k : ℕ) (hD : 2 ≤ D) :
    (fcFaceBlockNet K k D).Nonempty ∧ ∀ q ∈ fcFaceBlockNet K k D, WinLabel q :=
  ⟨fcFaceNet_nonempty _ _,fcFaceNet_good (fcFaceRatio_good hD).1 (fcFaceRatio_good hD).2 _⟩

theorem fcFace_geo_block (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) (hD : 2 ≤ D)
    (hl : -log (altMinimum u) - log (altMinimum v) ≤ k*K) :
    FcFaceGap u v (fcFaceBlockNet K k D) (k*K / D) := by
  obtain ⟨hp,hu⟩ := fcFaceRatio_good hD
  refine fcFace_geo_gap hx hy u v hp hu hl ?_
  unfold fcFaceRatio
  push_cast
  rw [sub_sub_cancel,div_eq_mul_inv,mul_comm]

/-- A one-copy spectral minimum works on every support frame on a power. -/
theorem fcFace_minimum_power (hx : (X 0).IsHermitian) (u : WinFace X)
    (U : WinFace (fun i => tensorPowerMat (X i) k)) :
    (altMinimum u)^k ≤ altMinimum U := by
  have h := winMoment_support_power (altMinimum_pos u) (altFrame_bounds hx u).1 k
  have he := winMoment_compress h (U.fixed 0) U.weakPos
  exact (Finset.le_inf'_iff _ _).mpr fun i _ =>
    binPadding_eigen_lower U.weakPos.1 he i

/-- One open rational grid, fixed before choosing the support frames,
    controls the full signed test at block length k with error k*K/D. -/
theorem fcFace_geo_power (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y)
    (hK : -log (altMinimum u) - log (altMinimum v) ≤ K)
    (k : ℕ) (hD : 2 ≤ D)
    (U : WinFace (fun i => tensorPowerMat (X i) k))
    (V : WinFace (fun i => tensorPowerMat (Y i) k)) :
    FcFaceGap U V (fcFaceBlockNet K k D) (k*K / D) := by
  refine fcFace_geo_block (fun i => tensorPowerMat_isQuantumState (hx i) k)
    (fun i => tensorPowerMat_isQuantumState (hy i) k) U V hD ?_
  have hu := log_le_log (pow_pos (altMinimum_pos u) k) (fcFace_minimum_power (hx 0).1.1 u U)
  have hv := log_le_log (pow_pos (altMinimum_pos v) k) (fcFace_minimum_power (hy 0).1.1 v V)
  rw [log_pow] at hu hv
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end QuantumCommon
