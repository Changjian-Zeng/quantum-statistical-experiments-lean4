import PinDiffJensen
import TracePositive

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

def tile (A B : Sq I) : Sq (I × I) := A ⊗ₖ Bᵀ

theorem tile_pos (p : A.PosSemidef) (q : B.PosSemidef) : (tile A B).PosSemidef :=
  p.kronecker q.transpose

theorem tile_mul (A B C D : Sq I) : tile A B * tile C D = tile (A*C) (D*B) := by
  rw [tile,tile,tile,← mul_kronecker_mul,transpose_mul]

theorem tile_conj (A B : Sq I) : (tile A B)ᴴ = tile Aᴴ Bᴴ := by
  rw [tile,tile,conjTranspose_kronecker]
  rfl

theorem tile_mono (p : A.PosSemidef) (q : D.PosSemidef) (h : A ≤ C) (g : B ≤ D) :
    tile A B ≤ tile C D := by
  have l := (tile_pos p (Matrix.le_iff.mp g)).add (tile_pos (Matrix.le_iff.mp h) q)
  rw [Matrix.le_iff]
  convert l using 1
  ext ⟨i,j⟩ ⟨u,v⟩ : 1
  simp only [tile,Matrix.add_apply,Matrix.sub_apply,kronecker_apply,transpose_apply]
  ring

theorem tile_scale (A B : Sq I) (a b : ℝ) :
    tile (a • A) (b • B) = (a*b) • tile A B := by
  simp only [tile,transpose_smul,smul_kronecker,kronecker_smul,smul_smul,mul_comm a b]

theorem tile_trace (p : B.PosSemidef) (A : Sq I) :
    (tile A B).trace.re = A.trace.re * B.trace.re := by
  rw [tile,Matrix.trace_kronecker,trace_transpose,Complex.mul_re,
    ← (Complex.nonneg_iff.mp p.trace_nonneg).2,mul_zero,sub_zero]

def test (U : Sq (I × I)) (A B : Sq I) : ℝ := (U * tile A B).trace.re

theorem test_mono (p : A.PosSemidef) (q : B.PosSemidef) (h : U ≤ V) :
    test U A B ≤ test V A B := by
  unfold test
  rw [Matrix.trace_mul_comm U,Matrix.trace_mul_comm V]
  exact diff_trace_mono (tile_pos p q) h

theorem test_tile (p : D.PosSemidef) (q : B.PosSemidef) (A C : Sq I) :
    test (tile C D) A B = (A*C).trace.re * (B*D).trace.re := by
  rw [test,tile_mul,tile,Matrix.trace_kronecker,trace_transpose,
    Matrix.trace_mul_comm C,Complex.mul_re]
  have h : (B*D).trace.im = 0 := by
    have e : (B*D).trace = (B*D)ᴴ.trace := by
      rw [conjTranspose_mul,p.isHermitian.eq,q.isHermitian.eq,Matrix.trace_mul_comm]
    rw [trace_conjTranspose,Complex.star_def] at e
    have l := congrArg Complex.im e
    rw [Complex.conj_im] at l
    linarith
  rw [h,mul_zero,sub_zero]

theorem test_conj (U : Sq (I × I)) (A B F : Sq I) :
    test (tile F F * U * tile F F) A B = test U (F * A * F) (F * B * F) := by
  unfold test
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
    tile_mul,tile_mul,Matrix.mul_assoc F A,Matrix.mul_assoc F B]

theorem trace_order (p : A.IsHermitian) (q : B.IsHermitian)
    (h : ∀ T : Sq I, T.PosSemidef → (T * A).trace.re ≤ (T * B).trace.re) : A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨q.sub p,fun x => ?_⟩
  have v := h _ (Matrix.posSemidef_vecMulVec_self_star x)
  rw [← sub_nonneg,← Complex.sub_re,← Matrix.trace_sub,← Matrix.mul_sub,Matrix.trace_mul_comm,
    Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm] at v
  exact Complex.nonneg_iff.mpr ⟨v, ((q.sub p).im_star_dotProduct_mulVec_self x).symm⟩

end StateWindow
#print axioms StateWindow.tile
#print axioms StateWindow.tile_pos
#print axioms StateWindow.tile_mul
#print axioms StateWindow.tile_conj
#print axioms StateWindow.tile_mono
#print axioms StateWindow.tile_scale
#print axioms StateWindow.tile_trace
#print axioms StateWindow.test
#print axioms StateWindow.test_mono
#print axioms StateWindow.test_tile
#print axioms StateWindow.test_conj
#print axioms StateWindow.trace_order
