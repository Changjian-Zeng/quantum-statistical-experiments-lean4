import JointReplacement
import ResidualSpectrum


noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {Y T P : I → Mat (Fin m)}
  {F : WordFold d n} {C K g ε t r η L : ℝ} {w : I → ℝ}

omit [Fintype I] [LinearOrder I] in
theorem weight_smul (Y : I → Mat (Fin m)) (w : I → ℝ) (i : I) :
    w i • Y i = (w i:ℂ) • Y i := by
  ext a b
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem retained_weight (hy : ∀ i, IsQuantumState (Y i)) (w : I → ℝ)
    (t : ℝ) (i : I) :
    (w i:ℂ) • Y i = (w i • Y i) * retainedProjector hy w t i +
      removed (rowBasis hy) (rowLevels hy w) t i := by
  rw [weight_smul,weighted_spectrum hy w,retained_form,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (rowBasis hy i)ᴴ (rowBasis hy i),basis_normal,Matrix.mul_one,
    Matrix.mul_assoc (rowBasis hy i) _ (diagonal _),diagonal_mul_diagonal]
  conv_lhs => rw [level_split (rowBasis hy) (rowLevels hy w) t i]
  congr 4
  funext k
  by_cases e : t ≤ rowLevels hy w i k <;> simp [keptLevel,e]

theorem retained_weight_floor (hy : ∀ i, IsQuantumState (Y i)) (w : I → ℝ)
    (t : ℝ) (i : I) :
    ((w i • Y i) * retainedProjector hy w t i -
      (t:ℂ) • retainedProjector hy w t i).PosSemidef := by
  rw [weight_smul,weighted_spectrum hy w,retained_form,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (rowBasis hy i)ᴴ (rowBasis hy i),basis_normal,Matrix.mul_one,
    Matrix.mul_assoc (rowBasis hy i),diagonal_mul_diagonal,
    ← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,← Matrix.mul_sub,
    ← diagonal_smul,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro k
  by_cases e : t ≤ rowLevels hy w i k
  · simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,ite_eq_left e,mul_one]
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨e,rfl⟩)
  simp [e]

theorem kept_floor {J : Type} [Fintype J] [DecidableEq J]
    {A S : Mat (Fin m)} {V : Matrix (Fin m) J ℂ} {v : J → ℝ}
    (floor : (A * S - (t:ℂ) • S).PosSemidef)
    (h : Vᴴ * V = 1) (f : S * V = V) (a : A * V = V * diagonal (fun k => (v k:ℂ)))
    (j : J) : t ≤ v j := by
  have z := (Complex.nonneg_iff.mp ((floor.conjTranspose_mul_mul_same V).diag_nonneg (i := j))).1
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,f,a,
    Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,h,Matrix.one_mul,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    diagonal_apply_eq,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at z
  exact sub_nonneg.mp z

theorem writeback_loss (hy : ∀ i, IsQuantumState (Y i)) (hw : prior w) (ht : 0 < t)
    (h : EffectControl X (fun i => w i • Y i) (retainedProjector hy w t) P L)
    (Z : I → Mat (Fin m)) (z : ∀ i, Z i =
      (w i • Y i) * (retainedProjector hy w t i - P i) +
        ∑ j, (w i • Y i) * jointBlock X (retainedProjector hy w t) i j)
    (M : I → Mat (Fin m)) (hm : ∀ i, (M i).PosSemidef ∧ (1-M i).PosSemidef) :
    ∑ i, |(M i * ((w i:ℂ) • Y i - Z i)).trace.re| ≤
      (Fintype.card I:ℝ) * m * t + L := by
  let Q := removed (rowBasis hy) (rowLevels hy w) t
  have low := removed_total (basis_normal hy) (rowLevels hy w) ht
  rw [Fintype.card_fin] at low
  refine le_trans ?_ (add_le_add low (h M (fun i => (hm i).1) (fun i => (hm i).2)))
  rw [discarded,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have p : (Q i).PosSemidef := (spectral_retains hy w hw.1 ht).rest i
  have u := (Complex.nonneg_iff.mp (positive_trace_product (hm i).1 p).1).1
  have b := (Complex.nonneg_iff.mp (positive_trace_product (hm i).2 p).1).1
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re] at b
  rw [retained_weight hy w t i,add_comm _ (Q i),add_sub_assoc,Matrix.mul_add,trace_add,
    Complex.add_re,z i]
  exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg u).le.trans (sub_nonneg.mp b))
    (Complex.abs_re_le_norm _))

end MultipleDecisions
