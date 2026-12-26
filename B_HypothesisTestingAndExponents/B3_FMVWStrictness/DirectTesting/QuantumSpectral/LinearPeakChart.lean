import QuantumSpectral.Chart

/-! Contact with the half-radius Hilbert–Schmidt ball and with each chart alternative. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {P Z Y : Space (m+1)}

/-- At the endpoint the common component contributes exactly one possible amplitude. -/
theorem chart_unit_face (hp : Corner P) (hy : sq Y ≤ 1/4) :
    ‖(P*Y).trace‖ ≤ 1/2 ∧ ((P*Y).trace = (1/2 : ℂ) → Y = (1/2 : ℝ) • P) := by
  have p : sq P = 1 := by rw [sq,hp.star,hp.idem,hp.tr,Complex.one_re]
  constructor
  · have b := sq_cauchy P Y
    rw [hp.star,p,Real.sqrt_one,one_mul] at b
    exact b.trans (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  intro e
  have q : (Yᴴ * P).trace = (1/2 : ℂ) := by
    rw [← hp.star,← conjTranspose_mul,trace_conjTranspose,e]
    norm_num
  apply sub_eq_zero.mp
  apply eq_zero_of_sq
  refine le_antisymm ?_ (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (Y - (1/2 : ℝ) • P)).trace_nonneg).1
  unfold sq at hy ⊢
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,hp.star,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,hp.idem,trace_sub,trace_smul,hp.tr,
    e,q,Complex.sub_re,Complex.smul_re,smul_eq_mul]
  norm_num
  linarith

theorem chart_alt_column (hp : Corner P) (hz : Z ∈ columnBall P) :
    chartAlt P Z * P = (1/4 : ℝ) • P + (slope m / 2) • Z := by
  have h : Zᴴ * P = 0 := by
    have k := congrArg conjTranspose hz.1
    rwa [conjTranspose_mul,hp.star,conjTranspose_zero] at k
  simp only [chartAlt,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,hp.idem,
    sub_self,hz.2.1,h,add_zero,smul_zero]

theorem chart_alt_face (hp : Corner P) (hz : Z ∈ columnBall P) (hy : Y*Yᴴ ≤ chartAlt P Z) :
    ‖(P*Y).trace‖ ≤ 1/2 ∧ ((P*Y).trace = (1/2 : ℂ) →
      P*Y = (1/2 : ℝ) • P ∧ (1-P)*Y*P = slope m • Z) := by
  have hc : P * chartAlt P Z * P = (1/4 : ℝ) • P := by
    rw [Matrix.mul_assoc,chart_alt_column hp hz,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_smul,hp.idem,hz.1,smul_zero,add_zero]
  have g : P * (Y*Yᴴ) * P = (P*Y)*(P*Y)ᴴ := by
    rw [conjTranspose_mul,hp.star]
    simp only [Matrix.mul_assoc]
  have k := (Matrix.le_iff.mp hy).mul_mul_conjTranspose_same P
  rw [hp.star,Matrix.mul_sub,Matrix.sub_mul,g,hc] at k
  have bound := sq_le_of_gram (Matrix.le_iff.mpr k)
  rw [trace_smul,hp.tr,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] at bound
  have face := chart_unit_face hp bound
  rw [← Matrix.mul_assoc,hp.idem] at face
  refine ⟨face.1,fun e => ⟨face.2 e,?_⟩⟩
  have hyP : Yᴴ * P = (1/2 : ℝ) • P := by
    have h := congrArg conjTranspose (face.2 e)
    rwa [conjTranspose_mul,conjTranspose_smul,hp.star,star_trivial] at h
  have z : P * (chartAlt P Z - Y*Yᴴ) * P = 0 := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hc,g,face.2 e,conjTranspose_smul,hp.star,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,hp.idem,smul_smul,show (1/2 : ℝ)*(1/2) = 1/4 by norm_num,
      sub_self]
  have u := zero_corner_right (Matrix.le_iff.mp hy) hp.star z
  rw [Matrix.sub_mul,chart_alt_column hp hz,Matrix.mul_assoc,hyP,Matrix.mul_smul,
    sub_eq_zero] at u
  have l := congrArg (fun M : Space (m+1) => (2:ℝ) • ((1-P)*M)) u.symm
  simp only [Matrix.mul_smul,Matrix.mul_add,smul_smul,Matrix.sub_mul,Matrix.one_mul,hp.idem,
    hz.1,sub_self,sub_zero,smul_zero,zero_add,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
    show 2*(slope m/2) = slope m by ring] at l
  simpa only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] using l

end QuantumSpectral

#print axioms QuantumSpectral.chart_unit_face
#print axioms QuantumSpectral.chart_alt_column
#print axioms QuantumSpectral.chart_alt_face
