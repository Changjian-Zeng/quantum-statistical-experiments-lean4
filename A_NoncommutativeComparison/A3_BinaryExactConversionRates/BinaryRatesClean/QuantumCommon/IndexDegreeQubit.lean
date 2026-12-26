import QuantumCommon.IndexEntireFrameChannel
import QuantumCommon.BinaryPTP
import Power

/-! A diagonal phase identifies a positive two by two factor from its
column masses and the squared modulus of its off-diagonal entry. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {S T : Sq (Fin 2)}

private theorem indexDegree_col (S : Sq (Fin 2)) (i : Fin 2) :
    colMass S i = Complex.normSq (S 0 i) + Complex.normSq (S 1 i) := by
  simp [colMass, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply]

private theorem indexDegree_diag_of_sq {x y : ℂ} (hx : 0 < x) (hy : 0 < y)
    (h : Complex.normSq x = Complex.normSq y) : x = y := by
  obtain ⟨hr,hi⟩ := Complex.pos_iff.mp hx
  obtain ⟨hs,hj⟩ := Complex.pos_iff.mp hy
  apply Complex.ext _ (hi.symm.trans hj)
  apply (sq_eq_sq₀ hr.le hs.le).mp
  simpa only [Complex.normSq_apply, ← hi, ← hj, zero_mul, add_zero, sq] using h

private theorem indexDegree_lower (hs : S.PosDef) : S 1 0 = star (S 0 1) := by
  exact congrArg (fun M : Sq (Fin 2) => M 1 0) hs.1.eq.symm

theorem indexDegree_qubit_diag (hs : S.PosDef) (ht : T.PosDef)
    (hc : colMass S = colMass T) (ho : Complex.normSq (S 0 1) = Complex.normSq (T 0 1))
    (i : Fin 2) : S i i = T i i := by
  apply indexDegree_diag_of_sq hs.diag_pos ht.diag_pos
  have he := congrFun hc i
  rw [indexDegree_col, indexDegree_col] at he
  fin_cases i
  · change Complex.normSq (S 0 0) + Complex.normSq (S 1 0) =
      Complex.normSq (T 0 0) + Complex.normSq (T 1 0) at he
    simp only [indexDegree_lower hs, indexDegree_lower ht, Complex.star_def,
      Complex.normSq_conj, ho, add_left_inj] at he
    exact he
  · exact add_left_cancel (ho ▸ he)

private theorem indexDegree_phase {x y : ℂ} (h : Complex.normSq x = Complex.normSq y) :
    ∃ u : ℂ, u * star u = 1 ∧ u * x = y := by
  by_cases hx : x = 0
  · have hy := Complex.normSq_eq_zero.mp (h.symm.trans (Complex.normSq_eq_zero.mpr hx))
    exact ⟨1, by simp, by simp [hx,hy]⟩
  · refine ⟨y / x, ?_, div_mul_cancel₀ _ hx⟩
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_div, ← h,
      div_self (mt Complex.normSq_eq_zero.mp hx), Complex.ofReal_one]

theorem indexDegree_qubit_phase (hs : S.PosDef) (ht : T.PosDef)
    (hc : colMass S = colMass T) (ho : Complex.normSq (S 0 1) = Complex.normSq (T 0 1)) :
    ∃ p : Fin 2 → ℂ, (diagonal p)ᴴ * diagonal p = 1 ∧ diagonal p * (diagonal p)ᴴ = 1 ∧
      T = diagonal p * S * (diagonal p)ᴴ := by
  obtain ⟨u,hu,hx⟩ := indexDegree_phase ho
  let p : Fin 2 → ℂ := ![u,1]
  have hp (i : Fin 2) : p i * star (p i) = 1 := by
    fin_cases i
    · exact hu
    · change (1 : ℂ) * star 1 = 1
      simp
  refine ⟨p,?_,?_,?_⟩
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact (mul_comm _ _).trans (hp i)
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    exact funext hp
  · have he := indexDegree_qubit_diag hs ht hc ho
    rw [diagonal_conjTranspose]
    ext i j : 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j
    · change T 0 0 = u * S 0 0 * star u
      rw [mul_comm u (S 0 0), mul_assoc, hu, mul_one, he]
    · simpa [p] using hx.symm
    · change T 1 0 = 1 * S 1 0 * star u
      rw [indexDegree_lower hs, indexDegree_lower ht, ← hx, star_mul, one_mul]
    · simp [p, he]

theorem indexDegree_qubit_exact (hs : S.PosDef) (ht : T.PosDef)
    (hc : colMass S = colMass T) (ho : Complex.normSq (S 0 1) = Complex.normSq (T 0 1))
    (d : Fin 2 → ℝ) :
    Exact (binaryRows (S*S) (S * realDiag d * S)) (binaryRows (T*T) (T * realDiag d * T)) ∧
    Exact (binaryRows (T*T) (T * realDiag d * T)) (binaryRows (S*S) (S * realDiag d * S)) := by
  obtain ⟨p,hu,hv,he⟩ := indexDegree_qubit_phase hs ht hc ho
  apply And.symm
  apply index_unitary_channels hu hv
  intro k
  fin_cases k
  · change T*T = diagonal p * (S*S) * (diagonal p)ᴴ
    rw [he]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (diagonal p)ᴴ (diagonal p), hu,
      Matrix.mul_one]
  · change T * realDiag d * T = diagonal p * (S * realDiag d * S) * (diagonal p)ᴴ
    have hd : (diagonal p)ᴴ * realDiag d = realDiag d * (diagonal p)ᴴ := by
      rw [realDiag, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    rw [he, Matrix.mul_assoc _ (diagonal p)ᴴ (realDiag d), hd]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (diagonal p)ᴴ (diagonal p), hu,
      Matrix.mul_one]

end QuantumCommon
