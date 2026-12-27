import AcoFCompress
import AcoFTrace

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

open scoped Matrix.Norms.L2Operator

theorem f_square {B : Sq I} (hp : B.PosDef) :
    ∃ V : Sq I, V.PosDef ∧ V * V = B := by
  have hs := CFC.sqrt_mul_sqrt_self B hp.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt B * CFC.sqrt B) := hs.symm ▸ hp.isUnit
  exact ⟨_,(CFC.sqrt_nonneg B).posSemidef.posDef_iff_isUnit.mpr
    (isUnit_of_mul_isUnit_left hu),hs⟩

theorem f_sand_pd {A B : Sq I} (ha : A.PosDef) (hb : B.PosDef) :
    (B * A * B).PosDef := by
  have h := ha.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hb.isUnit)
  rwa [hb.isHermitian.eq] at h

theorem f_root {A B : Sq I} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ M : Sq I, M.PosDef ∧ A = M*B*M := by
  obtain ⟨V,hv,he⟩ := f_square hb
  obtain ⟨H,hh,hh'⟩ := f_square (f_sand_pd ha hv)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hv.isUnit
  have hl := Matrix.nonsing_inv_mul V hd
  have hr := Matrix.mul_nonsing_inv V hd
  refine ⟨_,f_sand_pd hh hv.inv,?_⟩
  rw [← he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V V⁻¹,hr,Matrix.one_mul,← Matrix.mul_assoc V⁻¹ V,hl,Matrix.one_mul,
    ← Matrix.mul_assoc H H,hh',← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul,
    Matrix.mul_assoc,hr,Matrix.mul_one]

theorem f_rebase [Nonempty I] (K : Bool → Sq I) (hk : ∀ i, (K i).PosDef) :
    ∃ (r : I → ℝ) (S : Bool → Sq I), (∀ i, 0 < r i) ∧ (S false).PosDef ∧
      S true = FDiag r * S false * FDiag r ∧ Exact K S ∧ Exact S K := by
  obtain ⟨M,hm,he⟩ := f_root (hk true) (hk false)
  let U : Sq I := hm.isHermitian.eigenvectorUnitary
  let r := hm.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hm.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self hm.isHermitian.eigenvectorUnitary
  have hd : M = U * FDiag r * Uᴴ := QCert.spec_eq hm.isHermitian
  have hs := mean_isometry_exact U (fun i => (hk i).posSemidef) hu
    (fun i => by rw [hv,Matrix.one_mul])
  have hp := (hk false).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr (IsUnit.of_mul_eq_one _ hv))
  refine ⟨r,fun i => Uᴴ*K i*U,hm.eigenvalues_pos,hp,?_,hs⟩
  dsimp only
  rw [he,hd]
  simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]

end ArithmeticCriticalObstruction
