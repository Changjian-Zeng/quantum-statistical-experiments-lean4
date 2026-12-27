import OuterComparison.OuterPrepareClass

/-! A pure anchor is the unique state on its support. Idempotence and
commutation are preserved by every tensor power, including the empty word. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory

variable {J : Type} [Fintype J] [DecidableEq J] {R W : Sq J}

theorem outer_pure_equal (hr : IsQuantumState R) (hp : R * R = R)
    (hw : IsQuantumState W) (hs : supportedIn W R) : W = R := by
  have l := domain_fix hw.1 hr.1 hs hp
  have r := congrArg Matrix.conjTranspose l
  rw [conjTranspose_mul, hw.1.1.eq, hr.1.1.eq] at r
  have b := outer_pure_block hr hp hw.1
  rwa [l, r, hw.2, Complex.one_re, one_smul] at b

omit [DecidableEq J] in
theorem outer_pure_power (hp : R * R = R) (n : ℕ) :
    tensorPowerMat R n * tensorPowerMat R n = tensorPowerMat R n := by
  rw [tensorPowerMat_mul, hp]

omit [DecidableEq J] in
theorem outer_pure_commute (hc : Commute R W) (n : ℕ) :
    Commute (tensorPowerMat R n) (tensorPowerMat W n) := by
  change tensorPowerMat R n * tensorPowerMat W n = tensorPowerMat W n * tensorPowerMat R n
  rw [tensorPowerMat_mul, tensorPowerMat_mul, hc.eq]

end QuantumCommon
