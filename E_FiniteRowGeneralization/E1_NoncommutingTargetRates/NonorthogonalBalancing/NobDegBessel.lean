import NobDegBasis

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

theorem word_bessel [Nonempty D] (U : D × D → Sq D)
    (hU : ∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0)
    (c : (J → D × D) → ℂ) (A : Sq (J → D))
    (ha : ∑ y, c y • wordSystem U y = A) (hA : ‖A‖ ≤ 1) :
    ∑ y, ‖c y‖^2 ≤ 1 := by
  have ht : (Aᴴ * A).trace = ↑(∑ y, ‖c y‖^2) * (Fintype.card (J → D):ℂ) := by
    rw [← ha,conjTranspose_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.ofReal_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,word_coeff U hU,
      ← mul_assoc,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  have hm : Aᴴ * A ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self A).nonneg).mp
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_mul hA hA (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have hr := posSemidef_trace_re_nonneg (Matrix.le_iff.mp hm)
  rw [Matrix.trace_sub,ht,Matrix.trace_one] at hr
  simp only [Complex.sub_re,Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hpos : (0:ℝ) < Fintype.card (J → D) := by positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith

theorem word_norm [Nonempty D] (U : D × D → Sq D) (hu : ∀ t, (U t)ᴴ * U t = 1)
    (w : J → D × D) : ‖wordSystem U w‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (wordSystem U w)
  rw [word_unitary U hu,norm_one] at he
  nlinarith [norm_nonneg (wordSystem U w)]

theorem word_fiber_bound [Nonempty D] (U : D × D → Sq D) (hu : ∀ t, (U t)ᴴ * U t = 1)
    {X : Type} [Fintype X] (c : X → ℂ) (f : X → J → D × D) (s : Finset X)
    (h : ∑ i, ‖c i‖^2 ≤ 1) {b : ℝ} (hb : 0 ≤ b) (hc : (s.card:ℝ) ≤ b^2) :
    ‖∑ i ∈ s, c i • wordSystem U (f i)‖ ≤ b := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,word_norm U hu,mul_one]
  have hs : ∑ i ∈ s, ‖c i‖^2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg ‖c i‖)).trans h
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖c i‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hb
  exact hsum.trans ((mul_le_of_le_one_right (by positivity) hs).trans hc)

end NonorthogonalBalancing
