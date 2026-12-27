import FiveEffect

namespace FiveLabelGain
open Matrix
open scoped Kronecker

def tagged (s : G) (x y z r : ℂ) : Matrix Codomain Codomain ℂ :=
  single (0,s) (0,s) x + single (0,s) (1,s) y +
  single (1,s) (0,s) z + single (1,s) (1,s) r

theorem sum_tagged (s : G) (x y z r : G → ℂ) :
    ∑ t, tagged s (x t) (y t) (z t) (r t) =
      tagged s (∑ t, x t) (∑ t, y t) (∑ t, z t) (∑ t, r t) := by
  simp only [tagged, Finset.sum_add_distrib, sum_single]

theorem target_tags (i : Row) :
    Y i ⊗ₖ Z i =
      ∑ s, tagged s (Y i 0 0 * label i s) (Y i 0 1 * label i s)
        (Y i 1 0 * label i s) (Y i 1 1 * label i s) := by
  ext ⟨x,s⟩ ⟨y,t⟩
  fin_cases x <;> fin_cases y <;>
    simp [Z, tagged, diagonal_apply, Matrix.sum_apply,
      single_apply, ite_and, mul_ite]

variable (A : Amplitudes)

theorem aa_term (s t : G) (x : ℂ) :
    (A.a s t : ℂ) * x * A.a s t = (T s t : ℂ) * x := by
  rw [mul_right_comm, a_square]

theorem dd_term (s t : G) (x : ℂ) :
    (A.d s t : ℂ) * x * A.d s t = ((U s t : ℂ) - tau s t / 2) * x := by
  rw [mul_right_comm, d_square]

theorem ac_term (s t : G) (x : ℂ) :
    (A.a s t : ℂ) * x * A.c s t = (tau s t : ℂ) * w * x := by
  rw [mul_right_comm, cross]

theorem ca_term (s t : G) (x : ℂ) :
    (A.c s t : ℂ) * x * A.a s t = (tau s t : ℂ) * w * x := by
  rw [mul_right_comm, mul_comm (A.c s t : ℂ), cross]

theorem cb_term (s t : G) (x : ℂ) :
    (A.c s t : ℂ) * x * A.c s t + (A.b s t : ℂ) * x * A.b s t =
      (tau s t : ℂ) / 2 * x := by
  rw [mul_right_comm, mul_right_comm (A.b s t : ℂ), ← add_mul, cb_square]

theorem skip_term (s t : G) (x : ℂ) :
    skip s t * x * skip s t = skip s t * x := by
  rw [mul_right_comm, skip_sq]

theorem local_action (s t : G) (M : Matrix Domain Domain ℂ) :
    ∑ j, L A s t j * M * (L A s t j)ᴴ =
    tagged s
      ((T s t : ℂ) * M (e,t) (e,t) + ((U s t : ℂ) - tau s t / 2) * M (f t,t) (f t,t)
        + skip s t * M (f s,t) (f s,t))
      ((tau s t : ℂ) * w * M (e,t) (f t,t))
      ((tau s t : ℂ) * w * M (f t,t) (e,t))
      ((tau s t : ℂ) / 2 * M (f t,t) (f t,t)) := by
  rw [Fin.sum_univ_four]
  simp only [L_zero, L_one, L_two, L_three, conjTranspose_add, conjTranspose_single,
    Matrix.add_mul, Matrix.mul_add, single_mul_mul_single, skip_star]
  simp only [RCLike.star_def, Complex.conj_ofReal, aa_term, dd_term, ac_term, ca_term, skip_term]
  rw [tagged, ← cb_term A, single_add, single_add, single_add]
  abel

end FiveLabelGain
