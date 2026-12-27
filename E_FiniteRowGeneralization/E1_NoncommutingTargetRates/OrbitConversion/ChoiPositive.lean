import ChoiEquations

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι I J : Type} [Fintype I] [Fintype J]

theorem choi_unit_test {M : Sq I} (hM : M.IsHermitian) {d : ℕ} (hd : 0 < d)
    (h : ∀ C : Sq I, C.PosSemidef → C.trace = (d:ℂ) → 0 ≤ (M*C).trace.re) :
    M.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg hM
  intro x
  let A := vecMulVec x (star x)
  have ha : A.PosSemidef := posSemidef_vecMulVec_self_star x
  have u : 0 ≤ (M*A).trace.re := by
    by_cases e : A = 0
    · simp [e]
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp ha.trace_nonneg
    have hr' : 0 < A.trace.re :=
      lt_of_le_of_ne hr fun ee => e (ha.trace_eq_zero_iff.mp (Complex.ext ee.symm hi.symm))
    let s := (d:ℝ) / A.trace.re
    have ps : 0 < s := div_pos (Nat.cast_pos.mpr hd) hr'
    have ht : (s • A).trace = (d:ℂ) := by
      rw [trace_smul]
      apply Complex.ext
      · simp only [Complex.smul_re,smul_eq_mul,Complex.natCast_re,s,div_mul_cancel₀ _ hr'.ne']
      · simp only [Complex.smul_im,smul_eq_mul,← hi,Complex.natCast_im,mul_zero]
    have g := h _ (ha.smul ps.le) ht
    rw [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul] at g
    exact nonneg_of_mul_nonneg_right g ps
  rw [show A = vecMulVec x (star x) from rfl,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at u
  exact Complex.nonneg_iff.mpr ⟨u,(hM.im_star_dotProduct_mulVec_self x).symm⟩

omit [Fintype J] in
theorem choi_image_hermitian {C : Sq (I × J)} {A : Sq I} (hc : C.IsHermitian)
    (ha : A.IsHermitian) : (linearOfChoi C A).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (∑ a, ∑ b, A a b * C (a,j) (b,i)) = ∑ a, ∑ b, A a b * C (a,i) (b,j)
  rw [Finset.sum_comm,star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [star_mul,ha.apply a b,hc.apply (a,i) (b,j),mul_comm]

variable [DecidableEq J] [Fintype ι]

omit [Fintype I] [Fintype J] in
theorem choi_test_hermitian {X : ι → Sq I} (hx : ∀ i, (X i).IsHermitian)
    {D : Sq I} (hd : D.IsHermitian) {H : ι → Sq J} (hh : ∀ i, (H i).IsHermitian) :
    (D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i).IsHermitian := by
  have kr {A : Sq I} {B : Sq J} (ha : A.IsHermitian) (hb : B.IsHermitian) :
      (A ⊗ₖ B).IsHermitian := by
    rw [IsHermitian,conjTranspose_kronecker,ha.eq,hb.eq]
  apply (kr hd isHermitian_one).add
  rw [IsHermitian,conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (kr (hx i).transpose (hh i)).eq

end QuantumCommon
