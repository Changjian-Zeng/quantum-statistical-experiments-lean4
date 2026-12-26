import ChannelBound

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {K X Y : Sq D}

theorem gram_restore {A B : Sq D} (h : A * B = 1) (T : Sq D) :
    Bᴴ * (Aᴴ * T * A) * B = T := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,h,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

theorem gram_change (hk : IsUnit K) :
    (Y*K)ᴴ * (Y*K) = Xᴴ*X ↔ Yᴴ*Y = (K⁻¹)ᴴ * (Xᴴ*X) * K⁻¹ := by
  have det := (Matrix.isUnit_iff_isUnit_det _).mp hk
  have e : (Y*K)ᴴ * (Y*K) = Kᴴ * (Yᴴ*Y) * K := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [e]
  constructor
  · intro h
    rw [← h,gram_restore (Matrix.mul_nonsing_inv _ det)]
  · intro h
    rw [h,gram_restore (Matrix.nonsing_inv_mul _ det)]

theorem negative_change (hk : IsUnit K) (_hx : X.PosDef) (_hy : Y.PosDef) :
    (Y*K)ᴴ * (Y*K) = Xᴴ*X ↔ Yᴴ*Y = (K⁻¹)ᴴ * (Xᴴ*X) * K⁻¹ :=
  gram_change hk

theorem positive_change (hk : IsUnit K) (hx : X.PosDef) (hy : Y.PosDef) :
    (Y*K)ᴴ * (Y*K) = Xᴴ*X ↔ (Yᴴ*Y)⁻¹ = K * (Xᴴ*X)⁻¹ * Kᴴ := by
  have det := (Matrix.isUnit_iff_isUnit_det _).mp hk
  have dx := (Matrix.isUnit_iff_isUnit_det _).mp
    (((Matrix.isUnit_conjTranspose X).mpr hx.isUnit).mul hx.isUnit)
  have dy := (Matrix.isUnit_iff_isUnit_det _).mp
    (((Matrix.isUnit_conjTranspose Y).mpr hy.isUnit).mul hy.isUnit)
  rw [gram_change hk]
  constructor
  · intro h
    rw [h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ det,Matrix.mul_assoc]
  · intro h
    have e := congrArg (fun M : Sq D => M⁻¹) h
    rw [Matrix.nonsing_inv_nonsing_inv _ dy,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      ← Matrix.conjTranspose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _ dx,
      ← Matrix.mul_assoc] at e
    exact e

end SingleSign

#print axioms SingleSign.gram_restore
#print axioms SingleSign.gram_change
#print axioms SingleSign.negative_change
#print axioms SingleSign.positive_change
