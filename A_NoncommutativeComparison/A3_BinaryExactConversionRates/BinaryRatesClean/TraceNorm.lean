import PairBound

noncomputable section
namespace ArcOrder
open Matrix CongruentForms JointGrid QCert RegularBridge ExteriorPowers SingleSign
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D] {A M N : Sq D}

theorem norm_peak [Nonempty D] (a : A.PosDef) : ‖A‖ = peak a.1.eigenvalues := by
  let f := fun i => (a.1.eigenvalues i : ℂ)
  have h (i) : ‖f i‖ = a.1.eigenvalues i := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a.eigenvalues_pos i)]
  have e : ‖A‖ = ‖f‖ := by
    conv_lhs => rw [a.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [e]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (peak_pos a.eigenvalues_pos).le).mpr ?_) ?_
  · exact fun i => (h i).trans_le (le_peak _ _)
  · exact peak_le fun i => (h i).symm.trans_le (norm_le_pi_norm _ _)

theorem trace_norm (a : A.PosDef) {q : ℝ} (p : 0 < q) :
    ‖A‖ ^ q ≤ (massPower A q).trace.re ∧
      (massPower A q).trace.re ≤ (Fintype.card D : ℝ) * ‖A‖ ^ q := by
  rcases isEmpty_or_nonempty D with empty | ne
  · simp [show A = 0 from Subsingleton.elim _ _, Matrix.trace, Real.zero_rpow p.ne']
  obtain ⟨P, hp, t, e⟩ := eigen_projection a.1
  have f := mass_power hp a.eigenvalues_pos q
  rw [e] at f
  rw [norm_peak a, f, eval_unit_trace t]
  constructor
  · obtain ⟨i, hi⟩ := peak_attained a.1.eigenvalues
    rw [hi]
    exact Finset.single_le_sum (f := fun j => a.1.eigenvalues j ^ q)
      (fun j _ => Real.rpow_nonneg (a.eigenvalues_pos j).le _) (Finset.mem_univ i)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Real.rpow_le_rpow (a.eigenvalues_pos j).le (le_peak _ j) p.le

theorem sandwich_norm (m : M.PosDef) (n : N.PosDef) {q : ℝ} (p : 0 < q) :
    (‖CFC.sqrt M * CFC.sqrt N‖ ^ 2) ^ q ≤ (massPower (CFC.sqrt M * N * CFC.sqrt M) q).trace.re ∧
      (massPower (CFC.sqrt M * N * CFC.sqrt M) q).trace.re ≤
        (Fintype.card D : ℝ) * (‖CFC.sqrt M * CFC.sqrt N‖ ^ 2) ^ q := by
  let U := CFC.sqrt M * CFC.sqrt N
  have h : U * Uᴴ = CFC.sqrt M * N * CFC.sqrt M := by
    unfold U
    rw [conjTranspose_mul, form_root_self, form_root_self, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (CFC.sqrt N) (CFC.sqrt N), CFC.sqrt_mul_sqrt_self _ n.posSemidef.nonneg]
  have t : ‖CFC.sqrt M * N * CFC.sqrt M‖ = ‖U‖ ^ 2 := by
    rw [← h, sq]
    simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_conjTranspose_mul_self Uᴴ
  have b := n.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt M)
  rw [form_root_self] at b
  have u := (form_sqrt_pos m).isUnit
  have r := trace_norm (b.posDef_iff_isUnit.mpr ((u.mul n.isUnit).mul u)) p
  rw [t] at r
  exact r

end ArcOrder
#print axioms ArcOrder.norm_peak
#print axioms ArcOrder.trace_norm
#print axioms ArcOrder.sandwich_norm
