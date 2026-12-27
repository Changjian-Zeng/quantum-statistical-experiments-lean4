import NcCostLaws
import NcCostTensor

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]
variable [Fintype D] [Fintype I] [Fintype O] [Fintype P] {M : ℝ}

theorem nu_atom_mul (h : 1 ≤ M) (a : Atom m D O P) (b : Atom m D I O) :
    Nu M (AtomMat a * AtomMat b) ≤ AtomWeight M a * AtomWeight M b := by
  obtain ⟨d,z,hz,he,hw⟩ := atom_join h a b
  rw [he]
  exact (nu_smul_le h z _).trans ((mul_le_of_le_one_left (nu_nonneg h _) hz).trans
    ((nu_atom_le h d).trans hw))

theorem nu_mul_atom_right (h : 1 ≤ M) (A : Super m D O P) (b : Atom m D I O) :
    Nu M (A * AtomMat b) ≤ Nu M A * AtomWeight M b := by
  rw [mul_comm (Nu M A)]
  apply le_mul_nu (zero_le_one.trans (atom_weight_ge h b))
  rintro s ⟨ι,_,c,a,ha,rfl⟩
  rw [← ha,Matrix.sum_mul,Finset.mul_sum]
  refine (nu_sum_le h _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.smul_mul]
  refine (nu_smul_le h _ _).trans ((mul_le_mul_of_nonneg_left (nu_atom_mul h (a i) b)
    (norm_nonneg (c i))).trans ?_)
  exact le_of_eq (by ring)

theorem nu_mul_le (h : 1 ≤ M) (A : Super m D O P) (B : Super m D I O) :
    Nu M (A * B) ≤ Nu M A * Nu M B := by
  apply le_mul_nu (nu_nonneg h A)
  rintro s ⟨ι,_,c,b,hb,rfl⟩
  rw [← hb,Matrix.mul_sum,Finset.mul_sum]
  refine (nu_sum_le h _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.mul_smul]
  refine (nu_smul_le h _ _).trans ((mul_le_mul_of_nonneg_left (nu_mul_atom_right h A (b i))
    (norm_nonneg (c i))).trans ?_)
  exact le_of_eq (by ring)

end NoncommutingTargetRates
