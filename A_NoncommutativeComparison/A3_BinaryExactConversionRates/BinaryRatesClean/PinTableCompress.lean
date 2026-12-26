import PinTableTest
import PinOrdLimitSpectral

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

open PinOrd (Projector)

theorem project_sub (h : Projector A) : Projector (1-A) := by
  exact ⟨Matrix.isHermitian_one.sub h.hermitian,by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero]⟩

theorem bound_conj (L : Sq I) (h : A ≤ B) : L*A*Lᴴ ≤ L*B*Lᴴ := by
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same L

theorem compress (h : Projector Q) (p : A.PosSemidef) (g : Commute Q A) :
    (Q * A).PosSemidef ∧ Q * A ≤ A := by
  constructor
  · have v := p.mul_mul_conjTranspose_same Q
    rwa [h.hermitian.eq,Matrix.mul_assoc,g.symm.eq,← Matrix.mul_assoc,h.square] at v
  · have v := p.mul_mul_conjTranspose_same (1-Q)
    rw [conjTranspose_sub,conjTranspose_one,h.hermitian.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul, Matrix.mul_assoc Q A,g.symm.eq,
      ← Matrix.mul_assoc,h.square,sub_self,sub_zero] at v
    exact Matrix.le_iff.mpr v

theorem compress_cap (t : Projector V) (p : U.PosSemidef) (g : Commute V U)
    (h : W * Wᴴ ≤ a • U) :
    (V * W) * (V * W)ᴴ ≤ a • U := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V W]
  apply (bound_conj V h).trans
  rw [Matrix.mul_smul,Matrix.smul_mul,t.hermitian.eq,Matrix.mul_assoc,g.symm.eq,
    ← Matrix.mul_assoc,t.square]
  have aux : V * (a • U) = a • (V * U) := Matrix.mul_smul _ _ _
  rw [← aux]
  exact (compress t (Matrix.nonneg_iff_posSemidef.mp
    ((posSemidef_self_mul_conjTranspose W).nonneg.trans h)) (g.smul_right _)).2

theorem tile_proj (h : Projector Q) : Projector (tile Q Q) := by
  exact ⟨by rw [Matrix.IsHermitian,tile_conj,h.hermitian.eq],by rw [tile_mul,h.square]⟩

theorem projected_error (t : Projector V) (q : Projector Q) (h : F.IsHermitian)
    (g : Commute V (tile Q Q)) (f : Commute F Q)
    (hw : W*Wᴴ ≤ a • tile Q Q) :
    let U := tile F F * (V*W)
    U*Uᴴ ≤ a • (tile (F*Q) (F*Q) * V * tile (F*Q) (F*Q)) := by
  intro U
  have j := bound_conj (tile F F * V) hw
  rw [Matrix.mul_smul,Matrix.smul_mul] at j
  have e : tile (F*Q) (F*Q) = tile F F * tile Q Q := by rw [tile_mul,f.eq]
  have y : tile F F * tile Q Q = tile Q Q * tile F F := by rw [tile_mul,tile_mul,f.eq]
  unfold U
  rw [← Matrix.mul_assoc,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ W]
  apply j.trans_eq
  rw [conjTranspose_mul,t.hermitian.eq,tile_conj,h.eq,e]
  congr 1
  rw [Matrix.mul_assoc _ V,g.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V V,t.square]
  rw [y,Matrix.mul_assoc _ V (tile Q Q * tile F F),← Matrix.mul_assoc V,g.eq]
  simp only [← Matrix.mul_assoc]
  rw [← y,Matrix.mul_assoc _ (tile Q Q) (tile Q Q),(tile_proj q).square]

end StateWindow
#print axioms StateWindow.project_sub
#print axioms StateWindow.bound_conj
#print axioms StateWindow.compress
#print axioms StateWindow.compress_cap
#print axioms StateWindow.tile_proj
#print axioms StateWindow.projected_error
