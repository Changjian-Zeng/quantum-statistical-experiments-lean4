import QuantumCommon.IndexDegreeRigidity

/-! The traceless part of a two by two matrix and its action on transpose. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {A B Z W : Sq (Fin 2)}

/-- Polarization of Cayley-Hamilton with one traceless factor. -/
theorem indexDegree_anticommute (hz : Z.trace = 0) (A : Sq (Fin 2)) :
    A * Z + Z * A = A.trace • Z + (A * Z).trace • (1 : Sq (Fin 2)) := by
  have he : Z 1 1 = -Z 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hz
    linear_combination hz
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, he] <;> ring

theorem indexDegree_traceless_square (hz : Z.trace = 0) (hh : Z.IsHermitian) (hn : Z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Z * Z = (c : ℂ) • (1 : Sq (Fin 2)) := by
  have he : Z * Z = (Z * Z) 0 0 • (1 : Sq (Fin 2)) := by
    have h : Z 1 1 = -Z 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hz
      linear_combination hz
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,h] <;> ring
  have hp := (Matrix.posSemidef_self_mul_conjTranspose Z).diag_nonneg (i := 0)
  rw [hh.eq] at hp
  have hne : (Z * Z) 0 0 ≠ 0 := by
    intro h
    apply hn
    rw [h,zero_smul] at he
    exact trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hh.eq,he,trace_zero])
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp (lt_of_le_of_ne hp (Ne.symm hne))
  refine ⟨((Z * Z) 0 0).re,hr,?_⟩
  have h : (((Z * Z) 0 0).re : ℂ) = (Z * Z) 0 0 := Complex.ext rfl hi
  rw [h]
  exact he

private theorem indexDegree_orthogonal_product (hz : Z.trace = 0) (hw : W.trace = 0)
    (ha : (A * Z).trace = 0) (hb : (A * W).trace = 0) : Commute A (Z * W) := by
  have he := indexDegree_anticommute hz A
  have hf := indexDegree_anticommute hw A
  rw [ha,zero_smul,add_zero] at he
  rw [hb,zero_smul,add_zero] at hf
  show A * (Z * W) = Z * W * A
  rw [← Matrix.mul_assoc, eq_sub_of_add_eq he, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc Z A W, eq_sub_of_add_eq hf, Matrix.mul_sub, Matrix.mul_smul,
    sub_sub_cancel, Matrix.mul_assoc]

theorem indexDegree_normal_product (hne : ¬ Commute A B) (hz : Z.trace = 0) (hw : W.trace = 0)
    (haz : (A * Z).trace = 0) (hbz : (B * Z).trace = 0)
    (haw : (A * W).trace = 0) (hbw : (B * W).trace = 0) :
    ∃ c : ℂ, Z * W = c • (1 : Sq (Fin 2)) :=
  indexDegree_qubit_scalar hne (indexDegree_orthogonal_product hz hw haz haw)
    (indexDegree_orthogonal_product hz hw hbz hbw)

/-- Conjugating a transpose by this real skew matrix gives the adjugate. -/
def indexDegree_skew : Sq (Fin 2) := !![0,1;-1,0]

theorem indexDegree_skew_unit : indexDegree_skew * indexDegree_skewᴴ = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,indexDegree_skew]

theorem indexDegree_adjugate (A : Sq (Fin 2)) :
    indexDegree_skew * Aᵀ = (A.trace • (1 : Sq (Fin 2)) - A) * indexDegree_skew := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,indexDegree_skew]

end QuantumCommon
