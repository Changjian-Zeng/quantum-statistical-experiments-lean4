import StatePair

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}

def sense (F : R → Matrix O I ℂ) (h : R → ℝ) (s : ℝ) (X : Matrix I I ℂ) :=
  ∑ r, exp (s*h r) • (F r * X * (F r)ᴴ)

def Trial (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (h : R → ℝ) (s C : ℝ) :=
  ∃ F : R → Matrix O I ℂ, (∑ r, (F r)ᴴ * F r = 1) ∧
    sense F h s X ≤ C • U ∧ sense F h (s-1) Y ≤ C • V

omit [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] in
theorem sub_le (e : H ≃ I) (g : X ≤ Y) : X.submatrix e e ≤ Y.submatrix e e := by
  have a := ((sub_nonneg.mpr g).posSemidef.submatrix e).nonneg
  exact sub_nonneg.mp a

omit [DecidableEq O] [DecidableEq G] in
theorem Trial.reorder (p : Trial X Y U V h s C) (e : H ≃ I) (f : G ≃ O) :
    Trial (X.submatrix e e) (Y.submatrix e e) (U.submatrix f f) (V.submatrix f f) h s C := by
  obtain ⟨F,tp,a,b⟩ := p
  let M := fun r => (F r).submatrix f e
  have l (Z : Matrix I I ℂ) (t : ℝ) :
      sense M h t (Z.submatrix e e) = (sense F h t Z).submatrix f f := by
    simp only [sense,M,conjTranspose_submatrix,submatrix_mul_equiv]
    ext i j
    simp only [Matrix.sum_apply,submatrix_apply,Matrix.smul_apply]
  refine ⟨M,?_,?_,?_⟩
  · simp only [M,conjTranspose_submatrix,submatrix_mul_equiv]
    have u := congrArg (fun T : Matrix I I ℂ => T.submatrix e e) tp
    rw [submatrix_one_equiv] at u
    rw [← u]
    ext i j
    simp only [Matrix.sum_apply,submatrix_apply]
  · rw [l]
    exact sub_le f a
  rw [l]
  exact sub_le f b

omit [Fintype O] [Fintype H] [DecidableEq O] [DecidableEq H] in
theorem extend_le (r : U ≤ V) (a : A.PosSemidef) : U ⊗ₖ A ≤ V ⊗ₖ A := by
  have t := ((sub_nonneg.mpr r).posSemidef.kronecker a).nonneg
  rw [show (V-U) ⊗ₖ A = V ⊗ₖ A - U ⊗ₖ A by ext; simp [sub_mul]] at t
  exact sub_nonneg.mp t

omit [DecidableEq O] in
theorem Trial.keep (p : Trial X Y U V h s C) (a : A.PosSemidef) (b : B.PosSemidef) :
    Trial (X ⊗ₖ A) (Y ⊗ₖ B) (U ⊗ₖ A) (V ⊗ₖ B) h s C := by
  obtain ⟨F,tp,l,r⟩ := p
  let M := fun r => F r ⊗ₖ (1 : Matrix H H ℂ)
  have w (Z : Matrix I I ℂ) (T : Matrix H H ℂ) (t : ℝ) :
      sense M h t (Z ⊗ₖ T) = (sense F h t Z) ⊗ₖ T := by
    simp only [sense,M,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
    ext ⟨i,j⟩ ⟨k,m⟩
    simp only [Matrix.sum_apply,Matrix.smul_apply,kronecker_apply,Complex.real_smul,Finset.sum_mul,mul_assoc]
  have g (W : Matrix O O ℂ) (T : Matrix H H ℂ) :
      (C • W) ⊗ₖ T = C • (W ⊗ₖ T) := by ext; simp [Complex.real_smul,mul_assoc]
  refine ⟨M,?_,?_,?_⟩
  · simp only [M,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    rw [← one_kronecker_one (m:=I) (n:=H)]
    conv => rhs; lhs; rw [← tp]
    ext ⟨i,j⟩ ⟨k,m⟩
    simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  · rw [w,← g]
    exact extend_le l a
  rw [w,← g]
  exact extend_le r b

end AngleAssembly