import QuantumCommon.AltSepError
import QuantumCommon.AltQuadRat

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder MatrixOrder

/-- Rational real and imaginary parts of every entry of a square matrix. -/
def altRatMatrix {I : Type} (L : I → I → ℚ × ℚ) : Sq I :=
  Matrix.of fun i j => altRatVec (L i) j

theorem altRatMatrix_dense (I : Type) : DenseRange (@altRatMatrix I) :=
  DenseRange.piMap (fun _ : I => altRatVec_dense I)

variable {I : Type} [Fintype I] [DecidableEq I] {A : Sq I}

/-- A finite list of strict scalar inequalities for a given rational factor. -/
def altGramCheck (A : Sq I) (L : I → I → ℚ × ℚ) (r : ℚ) : Prop :=
  0 < r ∧ ∀ i, ∑ j, ‖A i j -
    ((altRatMatrix L)ᴴ * altRatMatrix L + (r : ℝ) • (1 : Sq I)) i j‖ < (r : ℝ)

/-- A positive definite matrix has a rational lower bound even on a
    zero-dimensional space. -/
theorem altPosDef_rat_lower (ha : A.PosDef) :
    ∃ r : ℚ, 0 < r ∧ (A - (r : ℝ) • (1 : Sq I)).PosSemidef := by
  let F (C : Sq I) := (A * C).trace.re
  have hp (C : Sq I) (hC : C ∈ altSlice I 1) : 0 < F C := by
    have h := positive_trace_product ha.posSemidef hC.1
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp h.1
    refine lt_of_le_of_ne hr ?_
    intro he
    have hz := h.2.mp (Complex.ext he.symm hi.symm)
    have h0 : C = 0 := ha.isUnit.mul_left_cancel (hz.trans (Matrix.mul_zero _).symm)
    have ht := hC.2
    simp [h0] at ht
  have hlow : ∃ r : ℚ, 0 < r ∧ ∀ C ∈ altSlice I 1, (r : ℝ) ≤ F C := by
    rcases (altSlice I 1).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, by simp [he]⟩
    have hf : Continuous F :=
      Complex.continuous_re.comp ((continuous_const.mul continuous_id).matrix_trace)
    obtain ⟨C, hC, hm⟩ := (altSlice_compact I 1).exists_isMinOn hn hf.continuousOn
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (hp C hC)
    exact ⟨r, by exact_mod_cast hr, fun _ hx => hr'.le.trans (hm hx)⟩
  obtain ⟨r, hr, h⟩ := hlow
  refine ⟨r, hr, altSlice_psd (ha.1.sub
    ((isHermitian_one : (1 : Sq I).IsHermitian).smul (by simp [IsSelfAdjoint])))
      one_pos ?_⟩
  intro C hC
  rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, hC.2,
    Complex.sub_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul, mul_one]
  exact sub_nonneg.mpr (h C hC)

/-- A continuous scalar error function dominating the complex norm may be
    used in every row. Vanishing at zero ensures necessity. -/
theorem altPosDef_iff_rat_error (ha : A.IsHermitian) (p : ℂ → ℝ)
    (hc : Continuous p) (hz : p 0 = 0) (hb : ∀ z, ‖z‖ ≤ p z) :
    A.PosDef ↔ ∃ (L : I → I → ℚ × ℚ) (r : ℚ), 0 < r ∧
      ∀ i, ∑ j, p (A i j -
        ((altRatMatrix L)ᴴ * altRatMatrix L + (r : ℝ) • (1 : Sq I)) i j) < (r : ℝ) := by
  constructor
  · intro hp
    obtain ⟨r, hr, hB⟩ := altPosDef_rat_lower hp
    obtain ⟨B, hB'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    rw [Matrix.star_eq_conjTranspose, sub_eq_iff_eq_add] at hB'
    let G (M : Sq I) := Mᴴ * M + (r : ℝ) • (1 : Sq I)
    let U := {M : Sq I | ∀ i, ∑ j, p (A i j - G M i j) < (r : ℝ)}
    have hG : Continuous G :=
      (continuous_id.matrix_conjTranspose.mul continuous_id).add continuous_const
    have hu : IsOpen U := by
      unfold U
      simp_rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt
        (continuous_finsetSum _ fun j _ => hc.comp (continuous_const.sub
          (hG.matrix_elem i j))) continuous_const
    have hmem : B ∈ U := by
      intro i
      have he : G B = A := hB'.symm
      simpa only [he, sub_self, hz, Finset.sum_const_zero] using
        (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
    obtain ⟨L, hL⟩ := (altRatMatrix_dense I).exists_mem_open hu ⟨B, hmem⟩
    exact ⟨L, r, hr, hL⟩
  · rintro ⟨L, r, _, h⟩
    apply altPosDef_gram_error (r := (r : ℝ)) ha (altRatMatrix L)
    intro i
    exact (Finset.sum_le_sum fun _ _ => hb _).trans_lt (h i)

/-- Every positive definite matrix admits rational Gram data with strict
    row error bounds. Conversely the bounds imply positive definiteness. -/
theorem altPosDef_iff_rat_gram (ha : A.IsHermitian) :
    A.PosDef ↔ ∃ (L : I → I → ℚ × ℚ) (r : ℚ), altGramCheck A L r :=
  altPosDef_iff_rat_error ha (fun z => ‖z‖) continuous_norm norm_zero (fun _ => le_rfl)

/-- Separate absolute errors on real and imaginary coordinates. -/
def altBoxCheck (A : Sq I) (L : I → I → ℚ × ℚ) (r : ℚ) : Prop :=
  0 < r ∧ ∀ i, ∑ j, (let z := A i j -
    ((altRatMatrix L)ᴴ * altRatMatrix L + (r : ℝ) • (1 : Sq I)) i j
    |z.re| + |z.im|) < (r : ℝ)

/-- The row test also works with absolute values alone. -/
theorem altPosDef_iff_rat_box (ha : A.IsHermitian) :
    A.PosDef ↔ ∃ (L : I → I → ℚ × ℚ) (r : ℚ), altBoxCheck A L r :=
  altPosDef_iff_rat_error ha (fun z => |z.re| + |z.im|)
    (Complex.continuous_re.abs.add Complex.continuous_im.abs) (by simp)
    Complex.norm_le_abs_re_add_abs_im

end QuantumCommon
