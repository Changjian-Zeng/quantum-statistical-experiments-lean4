import SmallWindows

/-! Real quadratic tests of the signed matrix inequalities. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

section
variable (u : WinFace X) (v : WinFace Y) (c : ℝ) (q : ℚ)

def altMatrix (C : Sq (u.W × v.W)) : Sq u.W :=
  let s := (q:ℝ)
  s⁻¹ • (u.columnᴴ * mpow (X 0) (-s) * u.column -
      (c^(-s)) • winDual C (v.columnᴴ * mpow (Y 0) (-s) * v.column))

def altQuad (x : u.W → ℂ) (C : Sq (u.W × v.W)) : ℝ :=
  (star x ⬝ᵥ (altMatrix u v c q C *ᵥ x)).re

theorem altMatrix_continuous : Continuous (altMatrix u v c q) := by
  have hc (Z : Sq u.W) : Continuous (fun C : Sq (u.W × v.W) => linearOfChoi C Z) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun C : Sq (u.W × v.W) => ∑ a, ∑ b, Z a b * C (a,i) (b,j))
    fun_prop
  have hd (M : Sq v.W) : Continuous (fun C : Sq (u.W × v.W) => winDual C M) := by
    apply continuous_matrix
    intro i j
    exact (Continuous.mul (continuous_const (y := M)) (hc (Matrix.single j i 1))).matrix_trace
  let s := (q:ℝ)
  let A := u.columnᴴ * mpow (X 0) (-s) * u.column
  let B := v.columnᴴ * mpow (Y 0) (-s) * v.column
  exact (continuous_const (y := s⁻¹)).smul ((continuous_const (y := A)).sub
    ((continuous_const (y := c^(-s))).smul (hd B)))

theorem altQuad_continuous (x : u.W → ℂ) : Continuous (altQuad u v c q x) :=
  Complex.continuous_re.comp ((continuous_const (y := star x)).dotProduct
    ((altMatrix_continuous u v c q).matrix_mulVec (continuous_const (y := x))))

theorem altMatrix_affine (C D : Sq (u.W × v.W)) (a b : ℝ) (hab : a+b=1) :
    altMatrix u v c q (a • C + b • D) =
      a • altMatrix u v c q C + b • altMatrix u v c q D := by
  have h (Z : Sq u.W) : linearOfChoi (a • C + b • D) Z =
      a • linearOfChoi C Z + b • linearOfChoi D Z := by
    ext i j : 1
    simp only [linearOfChoi, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.add_apply,
      Matrix.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib, Finset.smul_sum]
  have hd (M : Sq v.W) : winDual (a • C + b • D) M =
      a • winDual C M + b • winDual D M := by
    ext i j : 1
    simp only [winDual, of_apply, h, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      Matrix.add_apply, Matrix.smul_apply]
  unfold altMatrix
  dsimp only
  rw [hd, show b = 1 - a by linarith only [hab]]
  module

theorem altQuad_line (x : u.W → ℂ) (C D : Sq (u.W × v.W)) (a b : ℝ)
    (hab : a+b=1) :
    altQuad u v c q x (a • C + b • D) =
      a * altQuad u v c q x C + b * altQuad u v c q x D := by
  unfold altQuad
  rw [altMatrix_affine u v c q C D a b hab, add_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re, Complex.real_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem altQuad_affine (x : u.W → ℂ) (C D : Sq (u.W × v.W)) (a b : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a+b=1) :
    altQuad u v c q x (a • C + b • D) =
      a * altQuad u v c q x C + b * altQuad u v c q x D :=
  altQuad_line u v c q x C D a b hab

theorem altMatrix_zero (C : Sq (u.W × v.W)) : altMatrix u v c 0 C = 0 := by
  simp [altMatrix]

end

variable {u : WinFace X} {v : WinFace Y} {c : ℝ} {C : Sq (u.W × v.W)}

theorem altMatrix_hermitian (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hC : WinSDP u v c ∅ C) (q : ℚ) : (altMatrix u v c q C).IsHermitian := by
  obtain ⟨Ψ,rfl,_,_⟩ := winSDP_iff.mp hC
  unfold altMatrix
  dsimp only
  rw [winDual_eq, ← winFace_read u hx, ← winFace_read v hy, winPower_eq, winPower_eq]
  have hu := ((mpow_posDef u.weakPos (-(q:ℝ))).posSemidef.conjTranspose_mul_mul_same u.J).1
  have hv := ((mpow_posDef v.weakPos (-(q:ℝ))).posSemidef.conjTranspose_mul_mul_same v.J).1
  refine IsHermitian.smul (hu.sub (IsHermitian.smul ?_ (by simp [IsSelfAdjoint])))
    (by simp [IsSelfAdjoint])
  have hd (M : Sq v.W) (hm : M.IsHermitian) : (meanDualApply Ψ M).IsHermitian := by
    simp only [IsHermitian, meanDualApply, conjTranspose_sum, conjTranspose_mul,
      conjTranspose_conjTranspose, hm.eq, Matrix.mul_assoc]
  exact hd _ hv

theorem altMatrix_psd_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hC : WinSDP u v c ∅ C) (q : ℚ) :
    (altMatrix u v c q C).PosSemidef ↔ ∀ x, 0 ≤ altQuad u v c q x C := by
  have h := altMatrix_hermitian hx hy hC q
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨fun e x => (Complex.nonneg_iff.mp (e.2 x)).1,
    fun e => ⟨h, fun x => Complex.nonneg_iff.mpr ⟨e x, (h.im_star_dotProduct_mulVec_self x).symm⟩⟩⟩

end QuantumCommon
