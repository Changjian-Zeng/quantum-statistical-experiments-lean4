import QuantumSpectral.SingleDom
import QuantumSpectral.SplitTestFactor

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {X : Space d}

def schattenBody (B : Space d) : Set (Space d) :=
  {X | schattenNorm X 2 ≤ 1 ∨
    (∃ Y, X = matPosRpow B (1/2) * Y ∧ opNorm Y ≤ 1) ∨
    ∃ h ∈ Ioo (0:ℝ) 1, ∃ Y, X = matPosRpow B (h/2) * Y ∧
      schattenNorm Y (2/(1-h)) ≤ 1}

theorem support_left_gram (B X : Space d) :
    matPosRpow B 0 * (X*Xᴴ) = X*Xᴴ ↔ matPosRpow B 0 * X = X := by
  constructor
  · intro e
    have eq : (1-matPosRpow B 0) * X * Xᴴ = 0 := by
      rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,e,sub_self]
    have y := annihilate_gram eq
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at y
    exact y.symm
  · intro e
    rw [← Matrix.mul_assoc,e]

theorem interior_factor_iff (pb : B.PosSemidef) (X : Space d) (hi : h ∈ Ioo (0:ℝ) 1) :
    (∃ Y, X = matPosRpow B (h/2) * Y ∧ schattenNorm Y (2/(1-h)) ≤ 1) ↔
      matPosRpow B 0 * (X*Xᴴ) = X*Xᴴ ∧
      (matPosRpow (tilt B (X*Xᴴ) h) (1/(1-h))).trace.re ≤ 1 := by
  have hp : 1 ≤ 1/(1-h) := (le_div_iff₀ (sub_pos.mpr hi.2)).mpr (by linarith [hi.1])
  rw [support_left_gram,← split_factor_iff pb X h hp]
  apply exists_congr
  intro Y
  rw [show (2:ℝ)/(1-h) = 2*(1/(1-h)) by ring, moment_norm_pow_iff _
    (by have := hi.2; positivity : 0 < 2 * (1 / (1 - h)))]

/-- The compact single-matrix hull, including both endpoints and singular B. -/
theorem schatten_body_eq (pb : B.PosSemidef) :
    hull (gramSet (flatStates d ∪ {B})) = schattenBody B := by
  ext X
  rw [single_gram_iff pb,single_dom_iff pb (posSemidef_self_mul_conjTranspose X)]
  unfold schattenBody
  simp only [mem_ofPred_eq,moment_hs_iff,moment_op_iff pb X]
  have e : (X*Xᴴ).trace.re = sq X := by rw [Matrix.trace_mul_comm]; rfl
  rw [e]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact exists_congr fun h => and_congr_right fun hi => (interior_factor_iff pb X hi).symm

theorem single_interpolation (pb : B.PosSemidef) :
    hull ({X : Space d | schattenNorm X 2 ≤ 1} ∪
      {X | ∃ Y, X = matPosRpow B (1/2) * Y ∧ opNorm Y ≤ 1}) = schattenBody B := by
  rw [← schatten_body_eq pb,single_gram_balls pb]
  simp only [moment_hs_iff,moment_op_iff pb]

def schattenUnion (T : Set (Space d)) (r : ℝ) : Set (Space d) :=
  {X | ∃ G ∈ bareRegion T, X ∈ schattenBody (Real.exp r • G)}

theorem schatten_union_eq (T : Set (Space d)) (r : ℝ) :
    singleUnion T r = schattenUnion T r := by
  ext X
  exact exists_congr fun G => and_congr_right fun hG => by
    rw [augmentedTests,image_singleton,schatten_body_eq (hG.1.smul (Real.exp_pos r).le)]

theorem union_hull_eq {T : Set (Space d)} (ht : StateFamily T) (ct : IsCompact T) (r : ℝ) :
    hull (schattenUnion T r) = commonHull T r := by
  rw [← schatten_union_eq,hull_singleUnion ht ct]

end QuantumSpectral
