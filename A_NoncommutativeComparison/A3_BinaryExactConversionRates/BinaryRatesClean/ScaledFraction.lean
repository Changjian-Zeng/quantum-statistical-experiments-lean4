import FractionInverse
import ScaledPower

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert WordFixed WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Sq I} {Y : Sq G} {L : Matrix G I ℂ} {r s : ℝ}

theorem angle_exp (p : X.PosSemidef) (r s : ℝ) :
    atAnglePower (exp r • X) (2*s) = exp (s*r) • atAnglePower X (2*s) := by
  have e : X * (1 : Sq I) = (exp (-r) : ℂ) • ((1 : Sq I) * (exp r • X)) := by
    rw [Matrix.mul_one,Matrix.one_mul,Complex.coe_smul,smul_smul,← exp_add,
      neg_add_cancel,exp_zero,one_smul]
  have h := scaled_power p (p.smul (exp_pos r).le) (exp_pos (-r)) e (-s)
  rw [Matrix.one_mul, Matrix.mul_one, neg_mul_neg, ← Real.exp_mul, neg_mul_neg,
    mul_comm r s] at h
  exact h

theorem scaled_fraction (px : X.PosDef) (py : Y.PosDef) (c : L * Lᴴ ≤ 1)
    (a : L * X * Lᴴ ≤ Real.exp r • Y) (hs : 0 < s) (hu : s < 1) :
    L * atAnglePower X (2*s) * Lᴴ ≤ Real.exp (s*r) • atAnglePower Y (2*s) ∧
    Lᴴ * atAnglePower Y (-2*s) * L ≤ Real.exp (s*r) • atAnglePower X (-2*s) := by
  have pd := py.smul (exp_pos r)
  obtain ⟨U,fu,x,P,p⟩ := atAngle_spectrum px.posSemidef
  obtain ⟨V,fv,y,Q,q⟩ := atAngle_spectrum pd.posSemidef
  have pt := mass_complete px p
  have qt := mass_complete pd q
  obtain ⟨ex,dx,ix⟩ := angle_fraction p pt px.posSemidef s
  obtain ⟨ey,dy,iy⟩ := angle_fraction q qt pd.posSemidef s
  have h := line_fraction p q pt qt c a hs hu
  rw [← ex,← ey] at h
  have v := kraus_inverse dx dy h
  rw [angle_exp py.posSemidef r s] at h
  refine ⟨h,?_⟩
  rw [ix,iy,show -2*s = 2*(-s) by ring,angle_exp py.posSemidef r (-s),
    neg_mul, exp_neg,Matrix.mul_smul, Matrix.smul_mul] at v
  have w := smul_le_smul_of_nonneg_left v (exp_pos (s*r)).le
  rw [smul_inv_smul₀ (exp_pos (s*r)).ne',show 2*(-s) = -2*s by ring] at w
  exact w

end AnchorLift
#print axioms AnchorLift.angle_exp
#print axioms AnchorLift.scaled_fraction
