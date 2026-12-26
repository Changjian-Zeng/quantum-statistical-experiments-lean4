import GroupAction

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
set_option maxHeartbeats 1500000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {E : J → Type} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)] {n : ℕ}

def familyMap (U : ∀ j, Matrix (E j) D ℂ) (t : ↥(typeSet J n)) :=
  Real.sqrt (multiplicity n t.val : ℝ) •
    (piMat (fun j => symAct (U j) (t.val j)) * splitIso D t)

theorem family_gram (U : ∀ j, Matrix (E j) D ℂ) (t : ↥(typeSet J n)) :
    (familyMap U t)ᴴ * familyMap U t = groupGram (fun j => (U j)ᴴ * U j) n t := by
  rw [familyMap,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (Nat.cast_nonneg _),conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (splitIso D t)ᴴ,piMat_star,piMat_mul]
  simp only [symAct_star,symAct_mul]
  rw [split_action,groupGram]

theorem family_cover {L : Type} {g : Packet L → ℝ} (U : ∀ j, Matrix (E j) D ℂ)
    (n : ℕ) (h : Covers g (∑ j, (U j)ᴴ * U j)) :
    Covers g (∑ t : ↥(typeSet J n), (familyMap U t)ᴴ * familyMap U t) := by
  simp only [family_gram]
  exact group_cover _ n h

end CongruentForms
#print axioms CongruentForms.familyMap
#print axioms CongruentForms.family_gram
#print axioms CongruentForms.family_cover