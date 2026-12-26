import FrameRemainder

noncomputable section
namespace MultipleDecisions
open Matrix
open scoped MatrixOrder ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J] {A P : Matrix H H ℂ}

omit [Fintype J] in
theorem spectral_column_zero {W : Matrix H J ℂ} {j : J}
    (h : ((Wᴴ * W) j j).re ≤ 0) (i : H) : W i j = 0 := by
  have aux (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm,RCLike.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,aux] at h
  have v : ‖W i j‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun k => ‖W k j‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm v (sq_nonneg _)))

variable [DecidableEq J] {U : Matrix H J ℂ} {x : J → ℝ}

theorem residual_spec_nonneg (ha : A.PosSemidef) (hu : Uᴴ * U = 1)
    (hv : A * U = U * diagonal (fun i => (x i : ℂ))) (j : J) : 0 ≤ x j := by
  have g := (Complex.nonneg_iff.mp ((ha.conjTranspose_mul_mul_same U).diag_nonneg (i := j))).1
  rwa [Matrix.mul_assoc,hv,← Matrix.mul_assoc,hu,Matrix.one_mul,
    diagonal_apply_eq,Complex.ofReal_re] at g

theorem residual_spec_cap [DecidableEq H] {a : ℝ}
    (h : (a • (1 : Matrix H H ℂ) - P * A * P).PosSemidef) (hu : Uᴴ * U = 1)
    (hp : P * U = U) (hc : Commute P A)
    (hv : A * U = U * diagonal (fun i => (x i : ℂ))) (j : J) : x j ≤ a := by
  have g := (Complex.nonneg_iff.mp ((h.conjTranspose_mul_mul_same U).diag_nonneg (i := j))).1
  have z : P * A * P * U = A * U := by
    rw [Matrix.mul_assoc,hp,hc.eq,Matrix.mul_assoc,hp]
  rw [Matrix.mul_assoc,Matrix.sub_mul,z,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_smul,hu,hv,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
    diagonal_apply_eq,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at g
  exact sub_nonneg.mp g

abbrev ResidualIndex (d : H → ℝ) := {i : H // d i ≠ 0}

variable [DecidableEq H]

theorem residual_columns (ha : A.PosSemidef) (hp : FrameProjection P) (hc : Commute P A) :
    ∃ (d : H → ℝ) (V : Matrix H (ResidualIndex d) ℂ) (y : ResidualIndex d → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = P ∧
      A * V = V * diagonal (fun j => (y j : ℂ)) ∧ ∀ j, 0 ≤ y j := by
  have g := ha.mul_mul_conjTranspose_same P
  rw [hp.hermitian.eq] at g
  let X := P * A * P + P
  have hh : X.IsHermitian := g.isHermitian.add hp.hermitian
  let d := hh.eigenvalues
  let U := hh.eigenvectorUnitary.val
  let W := P * U
  let D := diagonal (fun i => (d i : ℂ))
  have il : Uᴴ * U = 1 := hh.eigenvectorUnitary.property.1
  have ir : U * Uᴴ = 1 := hh.eigenvectorUnitary.property.2
  have sp : X = U * D * Uᴴ := hh.spectral_theorem
  have col : X * U = U * D := by rw [sp,Matrix.mul_assoc _ Uᴴ,il,Matrix.mul_one]
  have px : P * X = X := by
    unfold X
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square]
  have fix (j : ResidualIndex d) (i : H) : W i j.val = U i j.val := by
    have eq : W * D = U * D := by
      unfold W
      rw [Matrix.mul_assoc,← col,← Matrix.mul_assoc,px]
    have e := congrArg (fun M => M i j.val) eq
    change (W * D) i j.val = (U * D) i j.val at e
    unfold D at e
    rw [mul_diagonal,mul_diagonal] at e
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr j.property) e
  have nil (j : H) (h : d j = 0) (i : H) : W i j = 0 := by
    have eq : Uᴴ * (P*A*P) * U + Wᴴ * W = D := by
      have b : Wᴴ * W = Uᴴ * P * U := by
        unfold W
        rw [conjTranspose_mul,hp.hermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ P P,hp.square]
      rw [b,← Matrix.add_mul,← Matrix.mul_add]
      change Uᴴ * X * U = D
      rw [Matrix.mul_assoc,col,← Matrix.mul_assoc,il,Matrix.one_mul]
    have t := congrArg (fun M => (M j j).re) eq
    change ((Uᴴ * (P*A*P) * U + Wᴴ * W) j j).re = (D j j).re at t
    unfold D at t
    rw [Matrix.add_apply,Complex.add_re,diagonal_apply_eq,Complex.ofReal_re,h] at t
    have v := (Complex.nonneg_iff.mp ((g.conjTranspose_mul_mul_same U).diag_nonneg (i := j))).1
    exact spectral_column_zero (j := j) (W := W) (by linarith only [v,t]) i
  let V : Matrix H (ResidualIndex d) ℂ := Matrix.of fun i j => U i j.val
  let y : ResidualIndex d → ℝ := fun j => d j.val - 1
  have iso : Vᴴ * V = 1 := by
    ext i j
    change (Uᴴ * U) i.val j.val = _
    rw [il]
    simp [Matrix.one_apply,Subtype.ext_iff]
  have full : V * Vᴴ = P := by
    have ww : W * Wᴴ = P := by
      unfold W
      rw [conjTranspose_mul,hp.hermitian.eq,← Matrix.mul_assoc,Matrix.mul_assoc P U Uᴴ,ir,
        Matrix.mul_one,hp.square]
    refine Eq.trans ?_ ww
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype
      (fun l => d l ≠ 0) (fun l => W i l * Wᴴ l j)]
    have z : (∑ l : {k : H // ¬d k ≠ 0}, W i l.val * Wᴴ l.val j) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [nil l.val (not_not.mp l.property),zero_mul]
    rw [z,add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_apply,conjTranspose_apply,fix l i,fix l j]
    rfl
  have vp : P * V = V := by rw [← full,Matrix.mul_assoc,iso,Matrix.mul_one]
  have spec : A * V = V * diagonal (fun j => (y j : ℂ)) := by
    have mid : X * V = A * V + V := by
      unfold X
      rw [Matrix.add_mul,Matrix.mul_assoc _ P V,vp,hc.eq,Matrix.mul_assoc,vp]
    have eq : A * V = X * V - V := by rw [mid,add_sub_cancel_right]
    rw [eq]
    ext i j
    rw [Matrix.sub_apply,mul_diagonal]
    change (X * U) i j.val - U i j.val = U i j.val * ↑(d j.val - 1)
    rw [col]
    unfold D
    rw [mul_diagonal,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
  exact ⟨d,V,y,iso,full,spec,residual_spec_nonneg ha iso spec⟩

end MultipleDecisions
