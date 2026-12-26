import QuantumCommon.FcRows

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {p : ℝ}

/-- The private flag contributes a dimension only at positive mass. -/
def fcFaceFlag (p : ℝ) : Matrix (Fin 2) { _j : Unit // p < 1 } ℂ :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

def fcFaceMass (p : ℝ) : Sq { _j : Unit // p < 1 } :=
  ((1 - p : ℝ) : ℂ) • 1

theorem fcFaceFlag_iso (p : ℝ) : (fcFaceFlag p)ᴴ * fcFaceFlag p = 1 := by
  ext i j : 1
  have h : i = j := Subsingleton.elim _ _
  simp [Matrix.mul_apply, Matrix.one_apply, fcFaceFlag, h]

theorem fcFaceFlag_mass (hp : p ≤ 1) :
    fcFaceFlag p * fcFaceMass p * (fcFaceFlag p)ᴴ =
      ((1 - p : ℝ) : ℂ) • Matrix.single 0 0 1 := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp [fcFaceMass]
  let _ : Unique { _j : Unit // p < 1 } := ⟨⟨⟨(), h⟩⟩, fun _ => Subsingleton.elim _ _⟩
  rw [fcFaceMass, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  congr 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,fcFaceFlag]

theorem fcFaceMass_pos (p : ℝ) : (fcFaceMass p).PosDef := by
  by_cases h : p < 1
  · exact scale_posDef PosDef.one (sub_pos.mpr h)
  have he : fcFaceMass p = 1 := by
    ext i j : 1
    exact (h i.property).elim
  rw [he]
  exact PosDef.one

variable {H T W : Type} [Fintype H] [Fintype T] [Fintype W]
  [DecidableEq H] [DecidableEq T] [DecidableEq W]

omit [DecidableEq H] [DecidableEq T] [DecidableEq W] [Fintype W] in
theorem fcFace_pad (J : Matrix H W ℂ) (A : Sq H) (B : Sq T) :
    (fromRows J (0 : Matrix T W ℂ))ᴴ * blk A B * fromRows J 0 = Jᴴ * A * J := by
  ext i j : 1
  simp [Matrix.mul_apply, Fintype.sum_sum_type, blk]


omit [DecidableEq H] [DecidableEq T] [DecidableEq W] in
theorem fcFace_proj (J : Matrix H W ℂ) (A : Sq H)
    (ha : J * Jᴴ * A = A) :
    fromRows J (0 : Matrix T W ℂ) * (fromRows J 0)ᴴ * blk A 0 = blk A 0 := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]
  simp [blk, fromBlocks_multiply, ha]

variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}

/-- Extend the weak frame by the private flag at row zero. -/
def fcFaceFrame (u : WinFace X) (p : ℝ) :
    Matrix (I ⊕ Fin 2) (u.H ⊕ { _j : Unit // p < 1 }) ℂ :=
  fromBlocks u.U 0 0 (fcFaceFlag p)

omit [DecidableEq I] in
theorem fcFaceFrame_iso (u : WinFace X) (p : ℝ) :
    (fcFaceFrame u p)ᴴ * fcFaceFrame u p = 1 := by
  simp [fcFaceFrame,fromBlocks_conjTranspose,fromBlocks_multiply,u.hu,fcFaceFlag_iso]

omit [DecidableEq I] in
theorem fcFaceFrame_row (u : WinFace X) (ht : p ≤ 1) :
    (fcFaceFrame u p)ᴴ * fcRows X ![p,1] 0 * fcFaceFrame u p =
      blk ((p : ℂ) • u.weak) (fcFaceMass p) := by
  simp only [fcRows, Matrix.cons_val_zero, ← fcFaceFlag_mass ht, fcFaceFrame,
    fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, Matrix.smul_mul,
    blk, WinFace.weak]
  rw [← Matrix.mul_assoc _ _ (fcFaceFlag p)ᴴ, ← Matrix.mul_assoc _ _ (fcFaceMass p),
    fcFaceFlag_iso, Matrix.one_mul, Matrix.mul_assoc (fcFaceMass p),
    fcFaceFlag_iso, Matrix.mul_one, smul_zero]

omit [DecidableEq I] in
theorem fcFaceFrame_anchor (u : WinFace X) (p : ℝ) :
    (fcFaceFrame u p)ᴴ * fcRows X ![p,1] 1 * fcFaceFrame u p =
      blk (u.Uᴴ * X 1 * u.U) 0 := by
  simp [fcRows,fcFaceFrame,fromBlocks_conjTranspose,fromBlocks_multiply,blk]

omit [DecidableEq I] in
theorem fcFaceFrame_fixed (u : WinFace X) (ht : p ≤ 1) (i : Fin 2) :
    fcFaceFrame u p * (fcFaceFrame u p)ᴴ * fcRows X ![p,1] i =
      fcRows X ![p,1] i := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · simp only [fcRows, Matrix.cons_val_zero, ← fcFaceFlag_mass ht, fcFaceFrame,
      fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, Matrix.mul_smul, smul_zero, u.fixed]
    rw [← Matrix.mul_assoc _ _ (fcFaceFlag p)ᴴ, ← Matrix.mul_assoc _ _ (fcFaceMass p),
      Matrix.mul_assoc _ (fcFaceFlag p)ᴴ, fcFaceFlag_iso, Matrix.mul_one]
  · simp [fcRows, fcFaceFrame, fromBlocks_conjTranspose, fromBlocks_multiply, u.fixed]

/-- The flagged face keeps the original anchor coordinate type at every
    positive retention, including one. -/
def fcFace (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1) : WinFace (fcRows X ![p,1]) where
  H := u.H ⊕ { _j : Unit // p < 1 }
  W := u.W
  U := fcFaceFrame u p
  J := fromRows u.J 0
  hu := fcFaceFrame_iso u p
  hj := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, u.hj]
  fixed := fcFaceFrame_fixed u ht
  anchor := by
    rw [fcFaceFrame_anchor]
    exact fcFace_proj _ _ u.anchor
  weakPos := by
    rw [fcFaceFrame_row u ht]
    exact blk_posDef (scale_posDef u.weakPos hp) (fcFaceMass_pos p)
  corePos := by
    rw [fcFaceFrame_anchor, fcFace_pad]
    exact u.corePos

omit [DecidableEq I] in
theorem fcFace_core (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1) :
    (fcFace u hp ht).core = u.core := by
  dsimp only [fcFace]
  change (fromRows u.J (0 : Matrix { _j : Unit // p < 1 } u.W ℂ))ᴴ *
    ((fcFaceFrame u p)ᴴ * fcRows X ![p,1] 1 * fcFaceFrame u p) * fromRows u.J 0 = _
  rw [fcFaceFrame_anchor, fcFace_pad]
  rfl

omit [DecidableEq I] in
theorem fcFace_power (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1) (s : ℝ) :
    winPower (fcFace u hp ht).weakPos (fcFace u hp ht).J s =
      (p ^ (-s)) • winPower u.weakPos u.J s := by
  rw [winPower_eq, winPower_eq]
  dsimp only [fcFace]
  change (fromRows u.J (0 : Matrix { _j : Unit // p < 1 } u.W ℂ))ᴴ *
    mpow ((fcFaceFrame u p)ᴴ * fcRows X ![p,1] 0 * fcFaceFrame u p) (-s) *
    fromRows u.J 0 = (p ^ (-s)) • (u.Jᴴ * mpow u.weak (-s) * u.J)
  have hu : u.weak.PosDef := u.weakPos
  erw [fcFaceFrame_row u ht, mpow_blk (scale_posDef hu hp) (fcFaceMass_pos p),
    fcFace_pad, mpow_scale hu hp, Matrix.mul_smul, Matrix.smul_mul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

theorem fcFace_read (u : WinFace X) (hp : 0 < p) (ht : p ≤ 1)
    (hx : (X 0).PosSemidef) (s : ℝ) :
    (fcFace u hp ht).columnᴴ * mpow (fcRows X ![p,1] 0) (-s) * (fcFace u hp ht).column =
      (p ^ (-s)) • (u.columnᴴ * mpow (X 0) (-s) * u.column) := by
  have hf : (fcRows X ![p,1] 0).PosSemidef := by
    simp only [fcRows, Matrix.cons_val_zero, ← fcFaceFlag_mass ht]
    exact blk_posSemidef (hx.smul (show (0 : ℂ) ≤ p by exact_mod_cast hp.le))
      ((fcFaceMass_pos p).posSemidef.mul_mul_conjTranspose_same _)
  rw [← winFace_read _ hf, ← winFace_read _ hx, fcFace_power]

end QuantumCommon
