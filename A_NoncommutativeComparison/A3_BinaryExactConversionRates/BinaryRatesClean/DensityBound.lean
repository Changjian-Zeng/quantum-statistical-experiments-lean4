import VectorTest

noncomputable section
namespace CircleLimits
open Matrix QCert ExteriorPowers QuantumCommon WindowBridge BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}

theorem direction_upper {b : ℝ} (hi : A ≤ b • (1 : Sq D))
    {x : D → ℂ} (e : star x ⬝ᵥ x = 1) : (star x ⬝ᵥ (A *ᵥ x)).re ≤ b := by
  have t := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hi).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec,
    dotProduct_smul, e, ← Complex.coe_smul, smul_eq_mul, mul_one, Complex.ofReal_re] at t
  exact sub_nonneg.mp t

theorem direction_lower {b : ℝ} (lo : b • (1 : Sq D) ≤ A)
    {x : D → ℂ} (e : star x ⬝ᵥ x = 1) : b ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have t := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp lo).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec,
    dotProduct_smul, e, ← Complex.coe_smul, smul_eq_mul, mul_one, Complex.ofReal_re] at t
  exact sub_nonneg.mp t

theorem density_eigen (h : A.PosDef) {b : ℝ} (hi : A ≤ b • (1 : Sq D)) (i : D) :
    h.1.eigenvalues i ≤ b := by
  have e := h.1.eigenvectorBasis.inner_eq_ite i i
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ite_eq_left rfl] at e
  have t := direction_upper hi e
  rw [h.1.mulVec_eigenvectorBasis, dotProduct_smul, e, ← Complex.coe_smul,
    smul_eq_mul, mul_one, Complex.ofReal_re] at t
  exact t

variable [Nonempty D]

theorem direction_density_sharp (h : A.PosDef) {l K : ℝ} (p : 0 < l) (u : 0 < K)
    (lo : l • (1 : Sq D) ≤ A) (hi : A ≤ (K*l) • (1 : Sq D))
    {x : D → ℂ} (e : star x ⬝ᵥ x = 1) :
    A.det.re / (star x ⬝ᵥ (A *ᵥ x)).re ^ Fintype.card D ≤ K ^ (Fintype.card D - 1) := by
  let a := (star x ⬝ᵥ (A *ᵥ x)).re
  have la : l ≤ a := direction_lower lo e
  have pa := p.trans_le la
  let f := h.1.eigenvalues
  obtain ⟨j, hj, m⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have low : f j ≤ a := by
    apply direction_lower (x := x) _ e
    obtain ⟨P, b, _, d⟩ := eigen_projection h.1
    rw [← d, binEval, ← b.total, Finset.smul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    exact smul_le_smul_of_nonneg_right (m i hi')
      (atAngle_proj_pos (b.herm i) (b.idem i)).nonneg
  have up (i : D) : f i ≤ K * a :=
    (density_eigen h hi i).trans (mul_le_mul_of_nonneg_left la u.le)
  have det : A.det.re = ∏ i, f i := by
    rw [h.1.det_eq_prod_eigenvalues]
    change (∏ i, (f i : ℂ)).re = _
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  apply (div_le_iff₀ (pow_pos pa _)).mpr
  rw [det, ← Finset.mul_prod_erase Finset.univ f hj]
  calc
    _ ≤ a * ∏ _ ∈ Finset.univ.erase j, K * a := by
      exact mul_le_mul low
        (Finset.prod_le_prod₀ (fun i _ => (h.eigenvalues_pos i).le) (fun i _ => up i))
        (Finset.prod_nonneg fun i _ => (h.eigenvalues_pos i).le) pa.le
    _ = K ^ (Fintype.card D - 1) * a ^ Fintype.card D := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hj, Finset.card_univ, mul_pow,
        mul_left_comm, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

theorem direction_density (h : A.PosDef) {l K : ℝ} (p : 0 < l) (u : 0 < K)
    (lo : l • (1 : Sq D) ≤ A) (hi : A ≤ (K*l) • (1 : Sq D))
    {x : D → ℂ} (e : star x ⬝ᵥ x = 1) :
    A.det.re / (star x ⬝ᵥ (A *ᵥ x)).re ^ Fintype.card D ≤ K ^ Fintype.card D := by
  have k : 1 ≤ K := by
    apply (mul_le_mul_iff_left₀ p).mp
    rw [one_mul]
    exact (direction_lower lo e).trans (direction_upper hi e)
  exact (direction_density_sharp h p u lo hi e).trans (pow_le_pow_right₀ k (Nat.sub_le _ _))

end CircleLimits
#print axioms CircleLimits.direction_upper
#print axioms CircleLimits.direction_lower
#print axioms CircleLimits.density_eigen
#print axioms CircleLimits.direction_density_sharp
#print axioms CircleLimits.direction_density
