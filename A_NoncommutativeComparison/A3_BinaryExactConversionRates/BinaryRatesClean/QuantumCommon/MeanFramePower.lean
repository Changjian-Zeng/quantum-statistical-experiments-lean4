import QuantumCommon.MeanFrame
import QuantumCommon.MeanFrameUnique
import Diag

/-! Identification on the positive definite cone, using real powers
from the continuous functional calculus. No restriction on the exponent. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix Unitary
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I] [DecidableEq I] {A B M : Sq I} {s : ℝ}

def weightedGeom (A B : Sq I) (s : ℝ) : Sq I :=
  mpow A (1/2) * mpow (mpow A (-1/2) * B * mpow A (-1/2)) s * mpow A (1/2)

theorem frame_unit_diag (U : Sq I) (hu : U * Uᴴ = 1) :
    pairField U (fun _ => 1) = 1 := by
  simpa [pairField] using hu

theorem frame_mpow_zero (ha : A.PosDef) : mpow A 0 = 1 := by
  rw [mpow_eq ha.1]
  simp only [Real.rpow_zero]
  exact frame_unit_diag _ (coe_mul_star_self ha.1.eigenvectorUnitary)

theorem hasMean_from_one (hb : B.PosDef) (s : ℝ) :
    HasMean 1 B s (mpow B s) := by
  let U := (hb.1.eigenvectorUnitary : Sq I)
  refine ⟨U,fun _ => 1,hb.1.eigenvalues,Unitary.isUnit_coe,fun _ => zero_le_one,
    fun i => (hb.eigenvalues_pos i).le,?_,spec_eq hb.1,?_⟩
  · exact (frame_unit_diag U (coe_mul_star_self hb.1.eigenvectorUnitary)).symm
  · have e (i : I) : edgeSeg 1 (hb.1.eigenvalues i) s = hb.1.eigenvalues i ^ s := by
      rw [edgeSeg,ite_eq_left ⟨zero_lt_one,hb.eigenvalues_pos i⟩,div_one,one_mul,
        Real.rpow_def_of_pos (hb.eigenvalues_pos i),mul_comm s]
    rw [operatorPath,funext e]
    exact mpow_eq hb.1 s

theorem hasMean_weightedGeom (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    HasMean A B s (weightedGeom A B s) := by
  have hp := mpow_posDef ha (1/2)
  have hn := mpow_posDef ha (-1/2)
  have hc := hn.isUnit.posDef_star_right_conjugate_iff.mpr hb
  rw [Matrix.star_eq_conjTranspose,hn.1.eq] at hc
  have h := hasMean_congr (hasMean_from_one hc s) hp.isUnit
  have e₁ : mpow A (1/2) * mpow A (1/2) = A := by
    rw [← mpow_add ha,show (1:ℝ)/2 + 1/2 = 1 by norm_num,mpow_one ha]
  have e₂ : mpow A (1/2) * mpow A (-1/2) = 1 := by
    rw [← mpow_add ha,show (1:ℝ)/2 + -1/2 = 0 by norm_num,frame_mpow_zero ha]
  have e₃ : mpow A (-1/2) * mpow A (1/2) = 1 := by
    rw [← mpow_add ha,show (-1:ℝ)/2 + 1/2 = 0 by norm_num,frame_mpow_zero ha]
  have hB : mpow A (1/2) * (mpow A (-1/2) * B * mpow A (-1/2)) * mpow A (1/2) = B := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e₂,Matrix.one_mul,Matrix.mul_assoc,e₃,Matrix.mul_one]
  rw [hp.1.eq,Matrix.mul_one,e₁,hB] at h
  exact h

theorem hasMean_eq_weightedGeom (ha : A.PosDef) (hb : B.PosDef) (h : HasMean A B s M) :
    M = weightedGeom A B s :=
  hasMean_unique h (hasMean_weightedGeom ha hb s)

end QuantumCommon
