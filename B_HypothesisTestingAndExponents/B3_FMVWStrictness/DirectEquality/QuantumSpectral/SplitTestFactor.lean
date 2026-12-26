import QuantumSpectral.SplitTestJensen
import QuantumSpectral.TensorMomentFactor

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {J : Type} [Fintype J]

variable {B M X U : Space d} {h : ℝ}

variable {D Y : Space d} {p : ℝ}

theorem split_schatten_contraction (hD : D * Dᴴ ≤ 1) (hd : Dᴴ * D ≤ 1)
    (Y : Space d) (hp : 1 ≤ p) :
    schattenNormPow (D * Y) (2*p) ≤ schattenNormPow Y (2*p) := by
  have hp0 := zero_lt_one.trans_le hp
  let H := isPSD_mul_conjTranspose Y
  let V : Space d := H.1.eigenvectorUnitary
  let x := H.1.eigenvalues
  have hv : V * Vᴴ = 1 := unitary_mul_conjTranspose H.1.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := unitary_conjTranspose_mul H.1.eigenvectorUnitary
  have diag : Y * Yᴴ = V * diagonal (fun j => (x j : ℂ)) * Vᴴ := isHermitian_spectral_eq H.1
  obtain ⟨U,hu,eq⟩ := moment_basis (posSemidef_self_mul_conjTranspose (D * Y)) hp0
  rw [moment_schatten (D*Y) hp0,← eq,
    schattenNormPow_eq_of_unitary_diag Y hv' hv x H.eigenvalues_nonneg diag,
    show 2*p/2 = p by ring]
  have e : D * Y * (D*Y)ᴴ = D * (V * diagonal (fun j => (x j : ℂ)) * Vᴴ) * Dᴴ := by
    rw [← diag,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [← basis_read,e,split_kernel_mix]
  exact split_substochastic hp x H.eigenvalues_nonneg (splitKernel D U V)
    (split_kernel_pos D U V) (split_kernel_row hD hu hv) (split_kernel_col hd hu hv)

theorem split_support_contraction (pb : B.PosSemidef) (Y : Space d) (hp : 1 ≤ p) :
    schattenNormPow (matPosRpow B 0 * Y) (2*p) ≤ schattenNormPow Y (2*p) := by
  let P := matPosRpow B 0
  have ph : Pᴴ = P := (isPSD_matPosRpow pb.isHermitian _).1.eq
  have id : P * P = P := supportProj_idem pb.isHermitian
  have bound : P ≤ 1 := by
    rw [Matrix.le_iff]
    have a := posSemidef_self_mul_conjTranspose (1-P)
    simpa only [Matrix.conjTranspose_sub,conjTranspose_one,ph,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,id,sub_self,sub_zero,zero_sub] using a
  exact split_schatten_contraction (D := P) (by rw [ph,id];exact bound)
    (by rw [ph,id];exact bound) Y hp

theorem split_schatten_tilt (pb : B.PosSemidef) (X : Space d) (h : ℝ) (hp : 0 < p) :
    schattenNormPow (matPosRpow B (-h/2) * X) (2*p) =
      (matPosRpow (tilt B (X*Xᴴ) h) p).trace.re := by
  rw [moment_schatten _ hp,Matrix.conjTranspose_mul,(isPSD_matPosRpow pb.isHermitian _).1.eq]
  simp only [tilt,Matrix.mul_assoc]

/-- The supported inverse factor is optimal among all representatives. -/
theorem split_factor_iff (pb : B.PosSemidef) (X : Space d) (h : ℝ) (hp : 1 ≤ p) :
    (∃ Y : Space d, X = matPosRpow B (h/2) * Y ∧ schattenNormPow Y (2*p) ≤ 1) ↔
    matPosRpow B 0 * X = X ∧ (matPosRpow (tilt B (X*Xᴴ) h) p).trace.re ≤ 1 := by
  rw [← split_schatten_tilt pb X h (zero_lt_one.trans_le hp)]
  constructor
  · rintro ⟨Y,e,k⟩
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,
      matPosRpow_mul_matPosRpow pb.isHermitian,matPosRpow_mul_matPosRpow pb.isHermitian,
      show -h/2 + h/2 = 0 by ring,zero_add]
    exact ⟨rfl,(split_support_contraction pb Y hp).trans k⟩
  · rintro ⟨e,k⟩
    refine ⟨matPosRpow B (-h/2) * X,?_,k⟩
    rw [← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pb.isHermitian,
      show h/2 + -h/2 = 0 by ring,e]

end QuantumSpectral
