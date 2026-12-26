import QuantumSpectral.Splitting

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {J : Type} [Fintype J]

variable {B M X U : Space d} {h : ℝ}

/-- Split a basis measurement across the spectral blocks. -/
def splitTest (G : Splitting B J) (U : Space d) (a : Fin d × J) : Space d :=
  G.P a.2 * basisTest U a.1 * G.P a.2

theorem split_pos (G : Splitting B J) (U : Space d) (a : Fin d × J) :
    (splitTest G U a).PosSemidef := by
  have hp : (basisTest U a.1).PosSemidef := posSemidef_vecMulVec_self_star _
  simpa only [G.herm,splitTest] using hp.mul_mul_conjTranspose_same (G.P a.2)

theorem split_sum (G : Splitting B J) (hu : U * Uᴴ = 1) :
    (∑ a, splitTest G U a) = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [splitTest,← Finset.sum_mul,← Finset.mul_sum,basis_sum U hu,
    Matrix.mul_one,G.idem,G.total]

theorem split_mass (G : Splitting B J) (hu : U * Uᴴ = 1) (i : Fin d) :
    ∑ j, expectation (G.P j) (basisTest U i) = 1 := by
  have h : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  rw [show (∑ j, expectation (G.P j) (basisTest U i)) =
      expectation (∑ j, G.P j) (basisTest U i) by
    simp only [expectation,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]]
  rw [G.total,basis_read,Matrix.mul_one,h,Matrix.one_apply_eq,Complex.one_re]

theorem split_label (G : Splitting B J) (U : Space d) (i : Fin d) (j : J) :
    expectation B (splitTest G U (i,j)) = G.b j * expectation (G.P j) (basisTest U i) := by
  change (B * (G.P j * basisTest U i * G.P j)).trace.re = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,G.eig,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,trace_mul_cycle,G.idem]
  rfl

theorem split_upper (G : Splitting B J) (hu : U * Uᴴ = 1) (i : Fin d) (j : J) :
    expectation B (splitTest G U (i,j)) ≤ G.b j := by
  rw [split_label]
  apply mul_le_of_le_one_right (G.nonneg j)
  apply le_trans _ (split_mass G hu i).le
  refine Finset.single_le_sum (fun k _ => expectation_positive ?_
    (show (basisTest U i).PosSemidef from posSemidef_vecMulVec_self_star _))
    (Finset.mem_univ j)
  simpa only [G.herm,G.idem] using Matrix.posSemidef_self_mul_conjTranspose (G.P k)

theorem split_tilt (G : Splitting B J) (pb : B.PosSemidef) (M U : Space d)
    (hh : 0 < h) (i : Fin d) (j : J) :
    expectation (tilt B M h) (splitTest G U (i,j)) =
    expectation M (splitTest G U (i,j)) / (G.b j)^h := by
  let R := matPosRpow B (-h/2)
  let c := (G.b j)^(-h/2)
  let P := G.P j
  let T := basisTest U i
  have rh : Rᴴ = R := (isPSD_matPosRpow pb.isHermitian _).1.eq
  have rp : R * P = (c:ℂ) • P := G.power _ (by linarith) j
  have pr : P * R = (c:ℂ) • P := by
    have e := congrArg Matrix.conjTranspose rp
    simpa only [Matrix.conjTranspose_mul,show Pᴴ = P from G.herm j,rh,
      Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] using e
  have cc : c * c = ((G.b j)^h)⁻¹ := by
    unfold c
    rcases (G.nonneg j).eq_or_lt with e|e
    · rw [← e,Real.zero_rpow (by linarith : -h/2 ≠ 0), Real.zero_rpow hh.ne',_root_.inv_zero,zero_mul]
    rw [← Real.rpow_add e,show -h/2 + -h/2 = -h by ring,Real.rpow_neg e.le]
  have e : (R * M * R * (P * T * P)).trace =
      (((c * c : ℝ):ℂ) * (M * (P * T * P)).trace) := by
    rw [Matrix.mul_assoc R M R,Matrix.mul_assoc R,trace_mul_comm R]
    simp only [Matrix.mul_assoc,pr,Matrix.mul_smul]
    rw [← Matrix.mul_assoc R P,rp]
    simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
      Complex.ofReal_mul,mul_assoc]
  change (R * M * R * (P * T * P)).trace.re = (M * (P * T * P)).trace.re / (G.b j)^h
  rw [e,cc,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,div_eq_mul_inv,
    mul_comm]

/-- Pinching bound tested against a single positive observable.
The proof only uses the sum of the blocks and their self-adjointness. -/
theorem split_observable (G : Splitting B J) (px : X.PosSemidef) {T : Space d}
    (pt : T.PosSemidef) :
    expectation X T ≤ (Fintype.card J:ℝ) * ∑ j, expectation X (G.P j * T * G.P j) := by
  let f := fun j k => expectation X (G.P j * T * G.P k)
  have pair (j k : J) : f j k + f k j ≤ f j j + f k k := by
    have p := pt.mul_mul_conjTranspose_same (G.P j - G.P k)
    rw [Matrix.conjTranspose_sub,G.herm,G.herm] at p
    have e := expectation_positive px p
    simp only [f,expectation,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at e ⊢
    linarith
  have main : (∑ j, ∑ k, f j k) = expectation X T := by
    simp only [f,expectation,← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,
      G.total,Matrix.mul_one,← Finset.sum_mul,Matrix.one_mul]
  have all := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => pair j k
  have flip : (∑ j, ∑ k, f k j) = expectation X T := by rw [Finset.sum_comm,main]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,main,flip] at all
  change expectation X T ≤ (Fintype.card J:ℝ) * ∑ j, f j j
  linarith only [all]

theorem split_cost (G : Splitting B J) (px : X.PosSemidef) (U : Space d) (i : Fin d) :
    expectation X (basisTest U i) ≤
      (Fintype.card J:ℝ) * ∑ j, expectation X (splitTest G U (i,j)) :=
  split_observable G px (show (basisTest U i).PosSemidef from posSemidef_vecMulVec_self_star _)

end QuantumSpectral
