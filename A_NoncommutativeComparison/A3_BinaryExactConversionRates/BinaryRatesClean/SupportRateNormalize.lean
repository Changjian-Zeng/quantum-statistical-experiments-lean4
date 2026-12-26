import SupportRateMeet

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

theorem contact_max {M : Sq D} (hp : M.PosSemidef) (hn : M ≠ 0) :
    ∃ (a : ℝ) (E : Sq D), 0 < a ∧ E ≠ 0 ∧ M ≤ a • (1 : Sq D) ∧ M * E = a • E := by
  obtain ⟨J, f, v, P, h⟩ := atAngle_spectrum hp
  have : Nonempty J := by
    by_contra e
    have : IsEmpty J := not_nonempty_iff.mp e
    exact hn (h.expand.symm.trans (Fintype.sum_empty _))
  obtain ⟨i, _, b⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨v i, P i, h.pos i, h.ne i, ?_, by simpa only [Complex.coe_smul] using h.eig i⟩
  have q : (∑ j, P j) ≤ (1 : Sq D) :=
    atAngle_proj_le Matrix.isHermitian_one (Matrix.one_mul _) h.sumH h.sum2 (Matrix.one_mul _)
  refine le_trans ?_ (smul_le_smul_of_nonneg_left q (h.pos i).le)
  rw [← h.expand, Finset.smul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Complex.coe_smul]
  exact smul_le_smul_of_nonneg_right (b j hj) (atAngle_proj_pos (h.herm j) (h.idem j)).nonneg

theorem contact_scale {G : Matrix I D ℂ} (hg : G ≠ 0) :
    ∃ (t : ℝ) (E : Sq D), 0 < t ∧ E ≠ 0 ∧
      (t • G)ᴴ * (t • G) ≤ 1 ∧ (t • G)ᴴ * (t • G) * E = E := by
  have h : Gᴴ * G ≠ 0 := by
    intro e
    exact hg (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [e, trace_zero]))
  obtain ⟨a, E, ha, he, b, f⟩ := contact_max (Matrix.posSemidef_conjTranspose_mul_self G) h
  have hi := inv_pos.mpr ha
  refine ⟨Real.sqrt a⁻¹, E, Real.sqrt_pos.mpr hi, he, ?_, ?_⟩
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hi.le]
    simpa only [inv_smul_smul₀ ha.ne'] using smul_le_smul_of_nonneg_left b hi.le
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hi.le, Matrix.smul_mul, f, inv_smul_smul₀ ha.ne']

theorem contact_frames [DecidableEq I] {G : Matrix I D ℂ} (hg : G ≠ 0) :
    ∃ (t : ℝ) (E : Sq D) (U : Matrix (I ⊕ D) I ℂ) (V : Matrix (I ⊕ D) D ℂ),
      0 < t ∧ E ≠ 0 ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * V = t • G ∧
      (t • G)ᴴ * (t • G) * E = E ∧ U * ((t • G) * E) = V * E := by
  obtain ⟨t, E, ht, he, b, f⟩ := contact_scale hg
  let W := t • G
  let S := CFC.sqrt (1 - Wᴴ * W)
  have s : Sᴴ * S = 1 - Wᴴ * W := by
    unfold S
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr b)]
  have z : S * E = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, s, Matrix.sub_mul,
      Matrix.one_mul, show Wᴴ * W * E = E from f, sub_self, Matrix.mul_zero, trace_zero]
  refine ⟨t, E, fromRows 1 0, fromRows W S, ht, he, ?_, ?_, ?_, f, ?_⟩
  · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, s,
      add_sub_cancel]
  · simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, W]
  · rw [fromRows_mul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, z]

end ArcRates
#print axioms ArcRates.contact_max
#print axioms ArcRates.contact_scale
#print axioms ArcRates.contact_frames
