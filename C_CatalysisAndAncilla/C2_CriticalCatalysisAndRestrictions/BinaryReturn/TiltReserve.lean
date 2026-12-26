import TiltBound

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}


variable {F L : Matrix I I ℂ} {P Q M : Matrix (H × O) (H × O) ℂ}
   {θ η c t d : ℝ}

theorem idle (v : V.PosSemidef) (tv : V.trace = 1) (f : F.PosSemidef) :
    Piece (X ⊗ₖ A) (Y ⊗ₖ B) (F ⊗ₖ (1 : Matrix H H ℂ))
      ((X*F).trace • (A ⊗ₖ V)) ((Y*F).trace • (B ⊗ₖ V)) := by
  obtain ⟨R,fr,K,tp,l,r⟩ := Piece.reset (X:=X) (Y:=Y) f v tv
  let e := Equiv.prodComm H O
  let D (i : R) := (K i ⊗ₖ (1 : Matrix H H ℂ)).submatrix e (Equiv.refl (I × H))
  have act (Z : Matrix I I ℂ) (T : Matrix H H ℂ)
      (g : ∑ i, K i * Z * (K i)ᴴ = (Z*F).trace • V) :
      ∑ i, D i * (Z ⊗ₖ T) * (D i)ᴴ = (Z*F).trace • (T ⊗ₖ V) := by
    have w (i : R) :
        D i * (Z ⊗ₖ T) * (D i)ᴴ = ((K i * Z * (K i)ᴴ) ⊗ₖ T).submatrix e e := by
      have z : (Z ⊗ₖ T) = (Z ⊗ₖ T).submatrix (Equiv.refl _) (Equiv.refl _) := rfl
      conv => lhs; lhs; rhs; rw [z]
      simp only [D,conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
        conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    simp only [w]
    ext ⟨i,j⟩ ⟨k,m⟩
    simp only [Matrix.sum_apply,submatrix_apply]
    change (∑ i' : R, (K i' * Z * (K i')ᴴ) j m * T i k) = (Z * F).trace * (T i k * V j m)
    rw [← Finset.sum_mul,← Matrix.sum_apply,g,Matrix.smul_apply,smul_eq_mul]
    ring
  refine ⟨R,fr,D,?_,act X A l,act Y B r⟩
  simp only [D,conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
    conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [← tp]
  ext ⟨i,j⟩ ⟨k,m⟩
  simp only [Matrix.sum_apply,submatrix_apply,Equiv.refl_apply,kronecker_apply,Finset.sum_mul]

theorem exclusive_piece (g : F.PosSemidef)
    (l : (X*F).trace = (θ:ℂ)) (r : (Y*F).trace = 0)
    (a : A.trace = 1) (b : B.trace = 1) (hp : 0 < θ)
    (p : P.PosSemidef) (tp : P.trace = (θ:ℂ)) :
    Piece (X ⊗ₖ A) (Y ⊗ₖ B) (F ⊗ₖ (1 : Matrix H H ℂ)) P 0 := by
  have q : ((θ:ℂ)⁻¹ • P).PosSemidef := by
    rw [← Complex.ofReal_inv,real_cast]
    exact p.smul (inv_pos.mpr hp).le
  have n : (θ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have e := Piece.reset (X:=X ⊗ₖ A) (Y:=Y ⊗ₖ B)
    (g.kronecker (show (1 : Matrix H H ℂ).PosSemidef from zero_le_one.posSemidef))
    q (by rw [trace_smul,tp,smul_eq_mul,inv_mul_cancel₀ n])
  simp only [← mul_kronecker_mul,Matrix.mul_one,trace_kronecker,l,r,a,b,mul_one,
    zero_smul,smul_inv_smul₀ n] at e
  exact e

omit [DecidableEq I] [DecidableEq O] [DecidableEq H] in
theorem reserve_row (v : V.PosSemidef) (a : A.PosSemidef) (ta : A.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1) (tm : M.trace = 1)
    (g : M ≤ C • (A ⊗ₖ U)) (hc : 0 ≤ c) (e : c * C = 1-t)
    (w : 1-c-θ ≤ t) :
    ∃ P : Matrix (H × O) (H × O) ℂ, P.PosSemidef ∧ P.trace = (θ:ℂ) ∧
      c • M + (1-c-θ) • (A ⊗ₖ V) + P = A ⊗ₖ blend t U V := by
  let T := c • M + (1-c-θ) • (A ⊗ₖ V)
  have l := smul_le_smul_of_nonneg_left g hc
  rw [smul_smul,e] at l
  have m : T ≤ A ⊗ₖ blend t U V := by
    rw [blend,kronecker_add,kronecker_smul,kronecker_smul]
    exact add_le_add l (smul_le_smul_of_nonneg_right w (a.kronecker v).nonneg)
  refine ⟨_,(sub_nonneg.mpr m).posSemidef,?_,add_sub_cancel _ _⟩
  simp only [T,trace_sub,trace_add,trace_smul,trace_kronecker,ta,tm,tu,tv,blend,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end AngleAssembly