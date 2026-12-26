import CompleteReturn

noncomputable section
namespace LieMemory
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem boundary_roots {d : ℕ} {M : Space d} (hm : M.PosDef) :
    ∃ P Q : Space d, Pᴴ = P ∧ Qᴴ = Q ∧ P * P = M ∧ P * Q = 1 ∧ Q * P = 1 := by
  let P := CFC.sqrt M
  have hp : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hs : P * P = M := CFC.sqrt_mul_sqrt_self _ hm.isStrictlyPositive.nonneg
  have hu : IsUnit P := isUnit_of_mul_isUnit_left (show IsUnit (P * P) from hs.symm ▸ hm.isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hu
  refine ⟨P,P⁻¹,hp,?_,hs,Matrix.mul_nonsing_inv _ hd,Matrix.nonsing_inv_mul _ hd⟩
  rw [Matrix.conjTranspose_nonsing_inv,hp]

theorem boundary_pair {d : ℕ} {M P Q W R : Space d}
    (_hp : Pᴴ = P) (hq : Qᴴ = Q) (hs : P * P = M)
    (hi : P * Q = 1) (hj : Q * P = 1)
    (hw : W.IsHermitian) (hm : Rᴴ * W * R = M) :
    let G := Q * (Rᴴ * W)
    let H := R * Q
    G * H = 1 ∧ H * G = 1 ∧ Gᴴ * G = W := by
  intro G H
  have gh : G * H = 1 := by
    unfold G H
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Rᴴ * W),hm,← hs,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hj,Matrix.one_mul,hi]
  have hg : H * G = 1 := mul_eq_one_comm.mp gh
  have eq : Gᴴ = W * H := by
    unfold G H
    rw [conjTranspose_mul,conjTranspose_mul,hq,hw.eq,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  refine ⟨gh,hg,?_⟩
  rw [eq,Matrix.mul_assoc,hg,Matrix.mul_one]

theorem column_entry_bound {d : ℕ} (A : Space d) (i j : Fin d) :
    ‖A i j‖ ^ 2 ≤ ((Aᴴ * A) j j).re := by
  have h : ‖A i j‖ ^ 2 ≤ ∑ k, ‖A k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [Matrix.mul_apply,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply] using h

theorem boundary_norms {d : ℕ} {W G H : Space d} {a b : ℝ}
    (ha : 0 < a) (hl : a • (1 : Space d) ≤ W) (hu : W ≤ b • (1 : Space d))
    (hg : G * H = 1) (hw : Gᴴ * G = W) :
    ∀ i j, ‖G i j‖ ≤ Real.sqrt |b| ∧ ‖H i j‖ ≤ Real.sqrt a⁻¹ := by
  have unit : Hᴴ * W * H = 1 := by
    rw [← hw,← Matrix.mul_assoc Hᴴ,← conjTranspose_mul,Matrix.mul_assoc,hg,
      conjTranspose_one,Matrix.one_mul]
  have lower := (Matrix.le_iff.mp hl).conjTranspose_mul_mul_same H
  rw [Matrix.mul_sub,Matrix.sub_mul,unit,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at lower
  intro i j
  have up := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hu).diag_nonneg (i := j))).1
  have low := (Complex.nonneg_iff.mp (lower.diag_nonneg (i := j))).1
  simp [Matrix.smul_apply] at up low
  have g := column_entry_bound G i j
  rw [hw] at g
  refine ⟨Real.le_sqrt_of_sq_le (g.trans (up.trans (le_abs_self b))),
    Real.le_sqrt_of_sq_le ((column_entry_bound H i j).trans ?_)⟩
  rw [← one_div,le_div_iff₀ ha,mul_comm]
  exact low

end LieMemory
