import FamilyMap

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2600000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {E : J → Type} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
    {A : Sq D} {B : ∀ j, Sq (E j)} {U : ∀ j, Matrix (E j) D ℂ} {s : J → ℝ} {n : ℕ}

theorem family_product (ha : A.PosDef) (h : ∀ j, U j * A * (U j)ᴴ ≤ s j • B j) (t : J → ℕ) :
    let W := piMat (fun j => symAct (U j) (t j))
    W * piMat (fun j => symAct A (t j)) * Wᴴ ≤
      (∏ j, s j ^ t j) • piMat (fun j => symAct (B j) (t j)) := by
  intro W
  unfold W
  rw [piMat_star,piMat_mul,piMat_mul,← piMat_smul]
  exact piMat_mono (fun j => (symAct_posDef ha (t j)).posSemidef.mul_mul_conjTranspose_same _)
    (fun j => symAct_order ha (h j) (t j))

theorem family_split (ha : A.PosDef) (h : ∀ j, U j * A * (U j)ᴴ ≤ s j • B j)
    (t : ↥(typeSet J n)) :
    let W := piMat (fun j => symAct (U j) (t.val j))
    (W * splitIso D t) * symAct A n * (W * splitIso D t)ᴴ ≤
      (∏ j, s j ^ t.val j) • piMat (fun j => symAct (B j) (t.val j)) := by
  intro W
  have step := (Matrix.le_iff.mp (split_order ha t)).mul_mul_conjTranspose_same W
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at step
  rw [conjTranspose_mul,Matrix.mul_assoc W,Matrix.mul_assoc W,← Matrix.mul_assoc _ (splitIso D t)ᴴ,
    ← Matrix.mul_assoc W]
  exact step.trans (family_product ha h t.val)

theorem family_order (ha : A.PosDef) (h : ∀ j, U j * A * (U j)ᴴ ≤ s j • B j)
    (t : ↥(typeSet J n)) :
    familyMap U t * symAct A n * (familyMap U t)ᴴ ≤
      ((multiplicity n t.val : ℝ) * ∏ j, s j ^ t.val j) • piMat (fun j => symAct (B j) (t.val j)) := by
  have z := (Matrix.le_iff.mp (family_split ha h t)).smul (Nat.cast_nonneg (α := ℝ) (multiplicity n t.val))
  rw [smul_sub,← Matrix.le_iff,smul_smul] at z
  rw [familyMap,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact z

end CongruentForms
#print axioms CongruentForms.family_product
#print axioms CongruentForms.family_split
#print axioms CongruentForms.family_order
