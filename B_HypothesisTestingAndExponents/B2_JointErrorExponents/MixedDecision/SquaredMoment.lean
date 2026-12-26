import CommutingPowers
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

omit [DecidableEq H] in
theorem sep_cycle (P Q R S : Mat H) :
    ((P * Q) * (R * S)).trace = ((Q * R) * (S * P)).trace := by
  rw [Matrix.mul_assoc, trace_mul_comm P]
  simp only [Matrix.mul_assoc]

theorem sep_square_pos [Nonempty H] (ha : A.PosDef) (hb : B.PosDef) :
    0 < ((A * B)^2).trace := by
  have p : (A * B * A).PosDef := by
    have h := hb.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit ha.isUnit)
    rwa [ha.isHermitian.eq] at h
  obtain ⟨le,z⟩ := positive_trace_product p.posSemidef hb.posSemidef
  have ne := mt z.mp (p.isUnit.mul hb.isUnit).ne_zero
  rw [sq, ← Matrix.mul_assoc]
  exact lt_of_le_of_ne le (Ne.symm ne)

theorem sep_square_identity (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A^2 * B^2).trace.re - ((A * B)^2).trace.re) =
      ((A*B-B*A)ᴴ * (A*B-B*A)).trace.re / 2 := by
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [sq,Complex.sub_re]
  rw [sep_cycle B A A B,trace_mul_comm (A*B) (B*A),sep_cycle B A B A]
  rw [sep_cycle B A A B]
  ring

theorem sep_square_difference (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    let X := spectralPow ha.isHermitian (s/2)
    let Y := spectralPow hb.isHermitian ((1-s)/2)
    quantumMoment ha.isHermitian hb.isHermitian s - ((X*Y)^2).trace.re =
      ((X*Y-Y*X)ᴴ * (X*Y-Y*X)).trace.re / 2 := by
  have t := sep_square_identity (pow_positive_matrix ha (s/2)).isHermitian
    (pow_positive_matrix hb ((1-s)/2)).isHermitian
  rw [sq,sq,pow_mul_matrix ha,pow_mul_matrix hb,add_halves,add_halves] at t
  exact t

theorem sep_square_strict (ha : IsFaithfulState A) (hb : IsFaithfulState B)
    (nc : ¬ Commute A B) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    let X := spectralPow ha.1.isHermitian (s/2)
    let Y := spectralPow hb.1.isHermitian ((1-s)/2)
    0 < ((X*Y)^2).trace.re ∧ ((X*Y)^2).trace.re <
      quantumMoment ha.1.isHermitian hb.1.isHermitian s := by
  have : Nonempty H := by
    by_contra! h
    have ht := ha.2
    simp [trace] at ht
  let X := spectralPow ha.1.isHermitian (s/2)
  let Y := spectralPow hb.1.isHermitian ((1-s)/2)
  have ne : X*Y ≠ Y*X := fun h => nc ((sep_commute_iff ha.1 hb.1
    (half_pos hs).ne' (half_pos (sub_pos.mpr ht)).ne').mp h)
  have p := Matrix.posSemidef_conjTranspose_mul_self (X*Y-Y*X)
  have nz := mt trace_conjTranspose_mul_self_eq_zero_iff.mp (sub_ne_zero.mpr ne)
  have lt := (Complex.pos_iff.mp (lt_of_le_of_ne p.trace_nonneg (Ne.symm nz))).1
  refine ⟨(Complex.pos_iff.mp (sep_square_pos (pow_positive_matrix ha.1 _)
    (pow_positive_matrix hb.1 _))).1,?_⟩
  apply sub_pos.mp
  exact (half_pos lt).trans_eq (sep_square_difference ha.1 hb.1 s).symm

omit [DecidableEq H] in
theorem sep_norm_square (M : Mat H) : (Mᴴ * M).trace.re = ∑ i, ∑ j, ‖M j i‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem sep_hilbert_schmidt (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    let X := spectralPow ha.isHermitian (s/2)
    let Y := spectralPow hb.isHermitian ((1-s)/2)
    quantumMoment ha.isHermitian hb.isHermitian s - ((X*Y)^2).trace.re =
      (∑ i, ∑ j, ‖(X*Y-Y*X) j i‖^2) / 2 := by
  dsimp only
  rw [← sep_norm_square]
  exact sep_square_difference ha hb s

theorem sep_square_eq_iff (ha : IsFaithfulState A) (hb : IsFaithfulState B)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    let X := spectralPow ha.1.isHermitian (s/2)
    let Y := spectralPow hb.1.isHermitian ((1-s)/2)
    ((X*Y)^2).trace.re = quantumMoment ha.1.isHermitian hb.1.isHermitian s ↔ Commute A B := by
  constructor
  · intro h
    by_contra nc
    exact (sep_square_strict ha hb nc hs ht).2.ne h
  intro h
  have g := (sep_commute_iff ha.1 hb.1 (half_pos hs).ne'
    (half_pos (sub_pos.mpr ht)).ne').mpr h
  have k := sep_square_difference ha.1 hb.1 s
  dsimp only at k
  rw [g.eq,sub_self,Matrix.mul_zero,trace_zero,Complex.zero_re,zero_div] at k
  rw [g.eq]
  exact (sub_eq_zero.mp k).symm

end MultipleDecisions