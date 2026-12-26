import BridgeAudit
noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {F G D : Type} [Fintype F] [Fintype G] [Fintype D]
    {A B : Sq F} {s t : ℝ}

theorem read_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ x, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re) : A ≤ B := by
  refine Matrix.le_iff.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hb.sub ha,fun x => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩)
  · rw [sub_mulVec,dotProduct_sub,Complex.sub_re]
    exact sub_nonneg.mpr (h x)
  · exact ((hb.sub ha).im_star_dotProduct_mulVec_self x).symm

theorem read_pos (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ x, exp (-s*t)*(star x ⬝ᵥ B *ᵥ x).re ≤ (star x ⬝ᵥ A *ᵥ x).re) :
    exp (-s*t) • B ≤ A := by
  apply read_le _ ha
  · intro x
    rw [smul_mulVec,dotProduct_smul,← Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact h x
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,hb.eq]

theorem read_neg (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ x, (star x ⬝ᵥ A *ᵥ x).re ≤ exp (-s*t)*(star x ⬝ᵥ B *ᵥ x).re) :
    A ≤ exp (-s*t) • B := by
  apply read_le ha
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,hb.eq]
  · intro x
    rw [smul_mulVec,dotProduct_smul,← Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact h x

omit [Fintype F] in
theorem expo_herm {P : D → Sq F} (hp : ∀ i, 0 ≤ P i) (x : D → ℝ) (s : ℝ) :
    (expo P x s).IsHermitian := by
  have he (i : D) := (hp i).posSemidef.isHermitian.eq
  rw [Matrix.IsHermitian,expo,binEval,conjTranspose_sum]
  simp only [conjTranspose_smul,star_trivial,he]

theorem dual_herm [DecidableEq F] [DecidableEq G] {B : Sq G}
    (Ψ : CPTPMap F G) (hb : B.IsHermitian) : (meanDualApply Ψ B).IsHermitian := by
  rw [Matrix.IsHermitian,meanDualApply,conjTranspose_sum]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hb.eq,Matrix.mul_assoc]

end RegularBridge
#print axioms RegularBridge.read_le
#print axioms RegularBridge.read_pos
#print axioms RegularBridge.read_neg
#print axioms RegularBridge.expo_herm
#print axioms RegularBridge.dual_herm
