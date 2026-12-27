import AcoFGap

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

theorem f_mono (Φ : CPTPMap I J) (B : Sq I) (C : Sq J) (m : I → ℝ) (r : J → ℝ)
    (hp : B.PosSemidef) (hr : ∀ j, 0 < r j) (hb : Φ.apply B = C)
    (ha : Φ.apply (FDiag m * B * FDiag m) = FDiag r * C * FDiag r) :
    (FDiag m*B).trace.re ≤ (FDiag r*C).trace.re := by
  have e := f_gap Φ B C m r hr hb ha
  have h := Finset.sum_nonneg (s := univ) (fun k _ =>
    f_weight_nonneg hp (FDiag r*Φ.kraus k-Φ.kraus k*FDiag m)
      (fun i => inv_pos.mpr (hr i)))
  rw [e] at h
  have h' := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re] at h'
  linarith

theorem f_force (Φ : CPTPMap I J) (B : Sq I) (C : Sq J) (m : I → ℝ) (r : J → ℝ)
    (hp : B.PosDef) (hr : ∀ j, 0 < r j) (hb : Φ.apply B = C)
    (ha : Φ.apply (FDiag m * B * FDiag m) = FDiag r * C * FDiag r)
    (he : (FDiag m*B).trace = (FDiag r*C).trace) (k : Fin Φ.krausLen) :
    FDiag r*Φ.kraus k = Φ.kraus k*FDiag m := by
  have e := f_gap Φ B C m r hr hb ha
  rw [he,sub_self,zero_sub,neg_add_cancel] at e
  have h := (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ =>
    f_weight_nonneg hp.posSemidef (FDiag r*Φ.kraus k-Φ.kraus k*FDiag m)
      (fun i => inv_pos.mpr (hr i)))).mp e k (mem_univ k)
  exact sub_eq_zero.mp (f_weight_zero hp (fun i => inv_pos.mpr (hr i)) h)

theorem f_pair (Φ : CPTPMap I J) (B : Sq I) (m : I → ℝ) (r : J → ℝ)
    (he : ∀ k, FDiag r*Φ.kraus k = Φ.kraus k*FDiag m) (x y : J)
    (hn : Φ.apply B x y ≠ 0) :
    ∃ a b, B a b ≠ 0 ∧ r x = m a ∧ r y = m b := by
  have hf (k : Fin Φ.krausLen) (x : J) (a : I) (h : Φ.kraus k x a ≠ 0) :
      r x = m a := by
    have e := congrArg (fun A : Matrix J I ℂ => A x a) (he k)
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at e
    exact Complex.ofReal_injective (mul_right_cancel₀ h (e.trans (mul_comm _ _)))
  by_contra hh
  apply hn
  simp only [CPTPMap.apply,CPMap.apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun b _ =>
    Finset.sum_eq_zero (fun a _ => ?_)))
  by_cases hu : Φ.kraus k x a = 0
  · simp [hu]
  by_cases hv : Φ.kraus k y b = 0
  · simp [hv]
  have e : B a b = 0 := by by_contra h; exact hh ⟨a,b,h,hf k x a hu,hf k y b hv⟩
  simp [e]

theorem f_match {X Y : Bool → Sq I} (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : X true = FDiag m * X false * FDiag m)
    (hy : Y true = FDiag m * Y false * FDiag m)
    (hp : (X false).PosDef) (he : ∀ i, X false i i = Y false i i)
    (h : Exact X Y) (x y : I) (hn : Y false x y ≠ 0) :
    ∃ a b, X false a b ≠ 0 ∧ m x = m a ∧ m y = m b := by
  obtain ⟨Φ,hΦ⟩ := h
  have ht : (FDiag m * X false).trace = (FDiag m * Y false).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,he]
  rw [← hΦ] at hn
  exact f_pair Φ _ m m (f_force Φ _ _ _ _ hp hm (hΦ false) (by rw [← hx,hΦ,hy]) ht) _ _ hn

end ArithmeticCriticalObstruction
