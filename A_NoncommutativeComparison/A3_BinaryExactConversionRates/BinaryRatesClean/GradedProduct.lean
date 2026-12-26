import SourceConclusion

noncomputable section
namespace CommonForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms NearForms Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L} {m n : ℕ}

theorem word_bound (u : Atom c X Y m) (v : Atom c X Y n) :
    (repeatMap u.U v.U)ᴴ * repeatMap u.U v.U ≤
      (u.b * v.b) • (1 : Sq ↥(typeSet X.D (m+n))) := by
  have e := tensor_order (posSemidef_conjTranspose_mul_self u.U)
    (posSemidef_conjTranspose_mul_self v.U) u.bound v.bound
  rw [smul_kronecker,kronecker_smul,smul_smul,one_kronecker_one] at e
  have b := (Matrix.le_iff.mp e).conjTranspose_mul_mul_same (binarySplit X.D m n)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,binary_iso] at b
  rw [repeat_gram]
  exact Matrix.le_iff.mpr b

theorem word_weight (u : Atom c X Y m) (v : Atom c X Y n) :
    weightFactor c (fun i => u.s i * v.s i) = weightFactor c u.s * weightFactor c v.s := by
  unfold weightFactor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (u.nn i) (v.nn i)

def wordProd (u : Atom c X Y m) (v : Atom c X Y n) : Atom c X Y (m+n) where
  U := repeatMap u.U v.U
  b := u.b * v.b
  s := fun i => u.s i * v.s i
  positive := mul_pos u.positive v.positive
  bound := word_bound u v
  nn := fun i => mul_nonneg (u.nn i) (v.nn i)
  order := fun i => repeat_order (X.hp i) (u.order i) (v.order i)
  valid := by rw [word_weight]; exact mul_pos u.valid v.valid

theorem word_mass (u : Atom c X Y m) (v : Atom c X Y n) (θ : ℝ) :
    (wordProd u v).mass θ = u.mass θ * v.mass θ := by
  simp only [Atom.mass,wordProd,word_weight u v,Real.mul_rpow u.positive.le v.positive.le,
    Real.mul_rpow u.valid.le v.valid.le]
  ring

theorem word_bilinear (u : Atom c X Y m) (v : Atom c X Y n) (x y : X.D → ℂ) :
    bilinearForm (pureCoord (m+n) x) (pureCoord (m+n) y) (wordProd u v).gram =
      bilinearForm (pureCoord m x) (pureCoord m y) u.gram *
      bilinearForm (pureCoord n x) (pureCoord n y) v.gram := by
  change star (pureCoord (m+n) x) ⬝ᵥ
      (((repeatMap u.U v.U)ᴴ * repeatMap u.U v.U) *ᵥ pureCoord (m+n) y) =
    (star (pureCoord m x) ⬝ᵥ ((u.Uᴴ * u.U) *ᵥ pureCoord m y)) *
    (star (pureCoord n x) ⬝ᵥ ((v.Uᴴ * v.U) *ᵥ pureCoord n y))
  rw [repeat_gram,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,repeat_pure,repeat_pure,paired_action,paired_inner]

end CommonForms
#print axioms CommonForms.word_bound
#print axioms CommonForms.word_weight
#print axioms CommonForms.wordProd
#print axioms CommonForms.word_mass
#print axioms CommonForms.word_bilinear