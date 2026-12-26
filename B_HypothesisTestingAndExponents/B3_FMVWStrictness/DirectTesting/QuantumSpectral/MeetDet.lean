import QuantumSpectral.MeetEndpoints

noncomputable section
namespace QuantumSpectral
open Set Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


def meetMinor (X : Space 4) (i j : Fin 4) : ℂ :=
  X 0 i * X 1 j - X 0 j * X 1 i

theorem meet_minor_poly (i j : Fin 4) : Poly (fun X => meetMinor X i j) := by
  unfold meetMinor
  conv => arg 1; ext X; rw [sub_eq_add_neg,← neg_one_mul]
  exact ((Poly.entry 0 i).mul (Poly.entry 1 j)).add
    ((Poly.const _).mul ((Poly.entry 0 j).mul (Poly.entry 1 i)))

theorem meet_minor_mod (x : ℂ) : ((‖x‖^2:ℝ) : ℂ) = star x * x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem meet_gram_diag (X : Space 4) (i : Fin 4) :
    ((((X*Xᴴ) i i).re : ℝ) : ℂ) = (X*Xᴴ) i i := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp
    ((posSemidef_self_mul_conjTranspose X).diag_nonneg (i:=i))).2

theorem meet_minor_square (X : Space 4) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ‖meetMinor X i j‖^2 =
      ((X*Xᴴ) 0 0).re * ((X*Xᴴ) 1 1).re - ‖(X*Xᴴ) 0 1‖^2 := by
  norm_num [Finset.sum_filter,Fin.sum_univ_succ]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,meet_gram_diag,
    meet_minor_mod,Complex.ofReal_add]
  norm_num [Fin.sum_univ_succ,meetMinor,Matrix.mul_apply,Matrix.conjTranspose_apply]
  ring


theorem meet_minor_det (X : Space 4) (i j : Fin 4) :
    ‖meetMinor X i j‖^2 ≤
      ((X*Xᴴ) 0 0).re * ((X*Xᴴ) 1 1).re - ‖(X*Xᴴ) 0 1‖^2 := by
  rw [← meet_minor_square]
  have sub (r s : Fin 4) (lt : r<s) : ‖meetMinor X r s‖^2 ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ‖meetMinor X i j‖^2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ∑ j ∈ Finset.univ.filter (i < ·), ‖meetMinor X i j‖^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ r))
    exact Finset.single_le_sum (f := fun j => ‖meetMinor X r j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
  rcases lt_trichotomy i j with l|e|g
  · exact sub i j l
  · rw [e,show meetMinor X j j = 0 by simp [meetMinor],norm_zero,zero_pow (by decide : 2≠0)]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · rw [show meetMinor X i j = -meetMinor X j i by rw [meetMinor,meetMinor,neg_sub],norm_neg]
    exact sub j i g

theorem meet_minor_norm (X : Space 4) (i j : Fin 4) :
    ‖meetMinor X i j‖^2 ≤ ((X*Xᴴ) 0 0).re * ((X*Xᴴ) 1 1).re :=
  (meet_minor_det X i j).trans (sub_le_self _ (sq_nonneg _))

theorem meet_minor_rho {X : Space 4} {t : ℝ} (gram : X*Xᴴ=t • shortRho) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ‖meetMinor X i j‖^2 = t^2/4 := by
  rw [meet_minor_square,gram]
  norm_num [shortRho,shortJ,Complex.real_smul]
  ring

theorem meet_minor_root (x y : ℝ) :
    meetMinor (shortDiag x y) 0 1 = ((x*y : ℝ) : ℂ) := by
  simp [meetMinor,shortDiag]

end QuantumSpectral

#print axioms QuantumSpectral.meetMinor
#print axioms QuantumSpectral.meet_minor_poly
#print axioms QuantumSpectral.meet_minor_mod
#print axioms QuantumSpectral.meet_gram_diag
#print axioms QuantumSpectral.meet_minor_square
#print axioms QuantumSpectral.meet_minor_det
#print axioms QuantumSpectral.meet_minor_norm
#print axioms QuantumSpectral.meet_minor_rho
#print axioms QuantumSpectral.meet_minor_root
