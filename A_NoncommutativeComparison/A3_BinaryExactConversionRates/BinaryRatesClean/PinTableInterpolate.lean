import PinRevEqualPower

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open RegularBridge WordFixed AnchorLift

theorem angle_mass (p : A.PosDef) (s : ℝ) :
    atAnglePower A (2*s) = massPower A s ∧ (massPower A s).PosDef := by
  have h := PinRev.mass_angle p (-s)
  rw [neg_neg,neg_mul_neg] at h
  exact ⟨h.1.symm,h.2⟩

theorem angle_one (s : ℝ) : atAnglePower (1:Sq I) (2*s) = 1 := by
  have h := PinRev.mass_exp (D:=I) 0 (-s)
  rw [exp_zero,one_smul,neg_neg,mul_zero,exp_zero,one_smul] at h
  exact (angle_mass Matrix.PosDef.one s).1.trans h

theorem angle_root (p : P.PosDef) {s : ℝ} (h : 0 < s) :
    atAnglePower (massPower P s) (2*s⁻¹) = P := by
  rw [(angle_mass (angle_mass p s).2 _).1]
  obtain ⟨L,m,r,d,e⟩ := mass_spectrum p
  rw [← e,mass_power r d,mass_power r (fun i => rpow_pos_of_pos (d i) s)]
  congr 1
  funext i
  rw [← rpow_mul (d i).le,mul_inv_cancel₀ h.ne',Real.rpow_one]

theorem interpolate {s : ℝ} (p : P.PosDef) (t : A.PosSemidef)
    (h : 1 < s) (x : A ≤ exp a • (1:Sq I)) (y : A ≤ exp b • massPower P s)
    (rate : (s-1)*a + b ≤ s*c) : A ≤ exp c • P := by
  let L := CFC.sqrt (exp (-a) • A)
  have ps := t.smul (exp_pos (-a)).le
  have e : L * Lᴴ = exp (-a) • A := by
    unfold L
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ ps.nonneg]
  have z : L * Lᴴ ≤ 1 := by
    rw [e]
    have g := smul_le_smul_of_nonneg_left x (exp_pos (-a)).le
    rwa [smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul] at g
  have r : L * (1:Sq I) * Lᴴ ≤ exp (-a+b) • massPower P s := by
    rw [Matrix.mul_one,e,exp_add,← smul_smul]
    exact smul_le_smul_of_nonneg_left y (exp_pos _).le
  have hs := zero_lt_one.trans h
  have g := (scaled_fraction Matrix.PosDef.one (angle_mass p s).2 z r
    (inv_pos.mpr hs) (inv_lt_one_of_one_lt₀ h)).1
  rw [angle_one,Matrix.mul_one,e,angle_root p hs] at g
  have q := smul_le_smul_of_nonneg_left g (exp_pos a).le
  rw [smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul,smul_smul,← exp_add] at q
  apply q.trans
  apply smul_le_smul_of_nonneg_right _ p.posSemidef.nonneg
  rw [exp_le_exp,← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ hs]
  linarith

end StateWindow
#print axioms StateWindow.angle_mass
#print axioms StateWindow.angle_one
#print axioms StateWindow.angle_root
#print axioms StateWindow.interpolate
