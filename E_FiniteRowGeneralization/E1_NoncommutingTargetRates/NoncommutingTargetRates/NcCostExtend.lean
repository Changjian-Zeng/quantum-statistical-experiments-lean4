import NcCostFactors
import NcDimBound
import NcExtend

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert

variable {m : ℕ} {D I O U : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

theorem dim_cd_entry (d : ℕ) : 5*(d:ℝ)^4 ≤ DimCd d := by
  have hd : (d:ℝ)^4 ≤ ((d:ℝ)+1)^8 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 4).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide))
  exact mul_le_mul (by norm_num) hd (by positivity) (by norm_num)

variable (h : 1 ≤ M) (L : Sq (U × U) →ₗ[ℂ] Sq (D × D))
    (hOne : L 1 = 1)
    (hBound : ∀ a b : U × U, ∀ i j, ‖L (Matrix.single a b 1) i j‖ ≤ 5)

include h hOne hBound in
omit [Fintype U] in
theorem letter_extend (a : Letter U) :
    LetterCost M (L (LetterMat a)) (LetterWeight (DimCd (Fintype.card D)*M) a) := by
  rcases a with _ | ⟨u,v⟩
  · change LetterCost M (L 1) 1
    rw [hOne]
    exact LetterCost.one
  · exact (LetterCost.entry h (hBound u v)).mono
      (mul_le_mul_of_nonneg_right (dim_cd_entry _) (zero_le_one.trans h))

include h hOne hBound in
omit [Fintype I] [Fintype O] in
theorem nu_extend_atom (a : Atom m U I O) :
    Nu M (ExtendSlots L (AtomMat a)) ≤ AtomWeight (DimCd (Fintype.card D)*M) a := by
  have he := extend_tensor L (fun j => LetterMat (a.1 j)) (Matrix.single a.2.1 a.2.2 1)
  exact le_trans (le_of_eq (congrArg (fun A => Nu M A) he)) (nu_tensor h _ _
    (fun j => letter_extend h L hOne hBound (a.1 j)) _ _)

include h hOne hBound in
theorem nu_extend (A : Super m U I O) :
    Nu M (ExtendSlots L A) ≤ Nu (DimCd (Fintype.card D)*M) A := by
  have he : ∀ a : Atom m U I O,
      Nu M (ExtendMap m I O L (AtomMat a)) ≤ 1 * AtomWeight (DimCd (Fintype.card D)*M) a :=
    fun a => by rw [one_mul]; exact nu_extend_atom h L hOne hBound a
  exact (nu_map_le h zero_le_one (ExtendMap m I O L) he A).trans (one_mul _).le

end NoncommutingTargetRates
