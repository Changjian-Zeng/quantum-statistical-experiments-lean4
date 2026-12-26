import PinTableKraus

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

theorem expand_pure (h : A.PosSemidef) :
    ∃ (x : I → ℝ) (u : I → I → ℂ), (∀ i, 0 ≤ x i) ∧
      (∀ i, (star (u i) ⬝ᵥ u i).re = 1) ∧
      A = ∑ i, x i • vecMulVec (u i) (star (u i)) := by
  let Z : Sq I := h.1.eigenvectorUnitary
  have l : Zᴴ * Z = 1 := Unitary.coe_star_mul_self _
  let x := h.1.eigenvalues
  have e : A = Z * diagonal (fun i => (x i : ℂ)) * Zᴴ := h.1.spectral_theorem
  refine ⟨x,fun i a => Z a i,h.eigenvalues_nonneg,?_,?_⟩
  · intro i
    have d := congrArg (fun T : Sq I => (T i i).re) l
    simpa only [dotProduct,Pi.star_apply,Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply_eq,Complex.one_re]
      using d
  · rw [e,← Matrix.sum_single_eq_diagonal,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ext a b : 1
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and,Complex.real_smul,Matrix.vecMulVec_apply]
    ring

theorem test_pure (U : Sq (I × I)) (x y : I → ℂ) :
    test U (vecMulVec x (star x)) (vecMulVec y (star y)) =
      let u := fun a : I × I => x a.1 * conj (y a.2)
      (star u ⬝ᵥ U *ᵥ u).re := by
  let u := fun a : I × I => x a.1 * conj (y a.2)
  have e : tile (vecMulVec x (star x)) (vecMulVec y (star y)) =
      vecMulVec u (star u) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [tile,kronecker_apply,transpose_apply,vecMulVec_apply,Pi.star_apply,
      Complex.star_def,u,map_mul,starRingEnd_self_apply]
    ring
  rw [test,e,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  
theorem test_sum (U : Sq (I × I)) (x y : I → ℝ) (M L : I → Sq I) :
    test U (∑ i, x i • M i) (∑ j, y j • L j) =
      ∑ i, ∑ j, (x i*y j) * test U (M i) (L j) := by
  have e : tile (∑ i, x i • M i) (∑ j, y j • L j) =
      ∑ i, ∑ j, (x i*y j) • tile (M i) (L j) := by
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp only [tile,kronecker_apply,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
      Finset.sum_mul,Finset.mul_sum,Complex.real_smul,Complex.ofReal_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [test,e,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,Complex.re_sum]

theorem test_product_bound (p : A.PosSemidef) (q : B.PosSemidef)
    (h : ∀ x y : I → ℂ, (star x ⬝ᵥ x).re = 1 → (star y ⬝ᵥ y).re = 1 →
        test U (vecMulVec x (star x)) (vecMulVec y (star y)) ≤ a) :
    test U A B ≤ a * A.trace.re * B.trace.re := by
  obtain ⟨x,u,xp,pu,e⟩ := expand_pure p
  obtain ⟨y,v,yp,pv,f⟩ := expand_pure q
  rw [e,f,test_sum]
  simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Complex.smul_re,
    smul_eq_mul,Matrix.trace_vecMulVec,dotProduct_comm _ (star _),pu,pv,mul_one]
  rw [Finset.mul_sum _ _ a,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact (mul_le_mul_of_nonneg_left (h _ _ (pu i) (pv j))
    (mul_nonneg (xp i) (yp j))).trans_eq (by ring)

end StateWindow
#print axioms StateWindow.expand_pure
#print axioms StateWindow.test_pure
#print axioms StateWindow.test_sum
#print axioms StateWindow.test_product_bound
