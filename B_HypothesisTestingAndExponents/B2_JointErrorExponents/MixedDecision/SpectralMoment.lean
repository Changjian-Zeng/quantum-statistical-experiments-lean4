import PowerTilt
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem pow_zero_matrix (h : A.IsHermitian) : spectralPow h 0 = 1 := by
  simpa [spectralPow] using (show h.eigenvectorUnitary.val * h.eigenvectorUnitary.valᴴ = 1 from
    h.eigenvectorUnitary.property.2)

theorem pow_one_matrix (h : A.IsHermitian) : spectralPow h 1 = A := by
  simp only [spectralPow,Real.rpow_one]
  exact h.spectral_theorem.symm

theorem pow_mul_matrix (h : A.PosDef) (s t : ℝ) :
    spectralPow h.isHermitian s * spectralPow h.isHermitian t =
    spectralPow h.isHermitian (s+t) := by
  let V := h.isHermitian.eigenvectorUnitary.val
  have e : Vᴴ * V = 1 := h.isHermitian.eigenvectorUnitary.property.1
  unfold spectralPow
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Vᴴ V,e,Matrix.mul_one,Matrix.mul_assoc V,diagonal_mul_diagonal]
  simp [Real.rpow_add (h.eigenvalues_pos _)]
  rfl

set_option maxHeartbeats 1000000 in
theorem pow_positive_matrix (h : A.PosDef) (s : ℝ) :
    (spectralPow h.isHermitian s).PosDef := by
  let U := h.isHermitian.eigenvectorUnitary
  have un : IsUnit U.val := ⟨⟨U.val,U.valᴴ,U.property.2,U.property.1⟩,rfl⟩
  let f := fun i => ((h.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)
  have fp (i) : 0 < f i := Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos (h.eigenvalues_pos i) s,rfl⟩
  have hp : (diagonal f).PosDef := Matrix.PosDef.diagonal fp
  exact hp.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit un)

theorem moment_pos (ha : IsFaithfulState A) (hb : IsFaithfulState B) (s : ℝ) :
    0 < quantumMoment ha.1.isHermitian hb.1.isHermitian s := by
  have : Nonempty H := by
    by_contra! h
    have ht := ha.2
    simp [trace] at ht
  have p := pow_positive_matrix ha.1 s
  have q := pow_positive_matrix hb.1 (1-s)
  obtain ⟨le,z⟩ := positive_trace_product p.posSemidef q.posSemidef
  have ne := (mt z.mp (p.isUnit.mul q.isUnit).ne_zero)
  exact (Complex.pos_iff.mp (lt_of_le_of_ne le (Ne.symm ne))).1

theorem moment_half (ha : IsFaithfulState A) (hb : IsFaithfulState B) (d : A ≠ B) :
    quantumMoment ha.1.isHermitian hb.1.isHermitian (1/2) < 1 := by
  let X := spectralPow ha.1.isHermitian (1/2)
  let Y := spectralPow hb.1.isHermitian (1/2)
  have xx : X * X = A := by
    unfold X
    rw [pow_mul_matrix ha.1,show (1:ℝ)/2+1/2=1 by norm_num,pow_one_matrix]
  have yy : Y * Y = B := by
    unfold Y
    rw [pow_mul_matrix hb.1,show (1:ℝ)/2+1/2=1 by norm_num,pow_one_matrix]
  have nx : X ≠ Y := by
    intro h
    exact d (xx.symm.trans (by rw [h,yy]))
  have nz : ((X-Y)ᴴ * (X-Y)).trace ≠ 0 := mt trace_conjTranspose_mul_self_eq_zero_iff.mp
    (sub_ne_zero.mpr nx)
  have t := (Complex.pos_iff.mp (lt_of_le_of_ne
    (Matrix.posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg nz.symm)).1
  have hx : Xᴴ = X := (pow_positive_matrix ha.1 _).isHermitian.eq
  have hy : Yᴴ = Y := (pow_positive_matrix hb.1 _).isHermitian.eq
  rw [conjTranspose_sub,hx,hy,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    xx,yy,trace_sub,trace_sub,trace_sub,trace_mul_comm Y,ha.2,hb.2] at t
  simp only [Complex.sub_re,Complex.one_re] at t
  rw [quantumMoment,show (1:ℝ)-1/2=1/2 by norm_num]
  change (X * Y).trace.re < 1
  linarith

end MultipleDecisions
