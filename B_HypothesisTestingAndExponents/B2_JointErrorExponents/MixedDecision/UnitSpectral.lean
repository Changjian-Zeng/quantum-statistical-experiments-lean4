import FoldedIntersection
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder

variable {A H : Type} [Fintype H] [DecidableEq H]
  {d : ℕ} {P : Mat (Fin d)} {w a : ℝ}

def unitColumn (V : Matrix H A ℂ) (x : A) : Matrix H Unit ℂ := of fun i _ => V i x

omit [DecidableEq H] in
theorem unit_cross (V : Matrix H A ℂ) (x y : A) :
    (unitColumn V x)ᴴ * unitColumn V y = of (fun _ _ : Unit => (Vᴴ * V) x y) := by
  ext i j
  rfl

omit [DecidableEq H] in
theorem unit_pair_trace (V : Matrix H A ℂ) (x y : A) :
    ((unitColumn V x * (unitColumn V x)ᴴ) *
      (unitColumn V y * (unitColumn V y)ᴴ)).trace.re = ‖(Vᴴ * V) x y‖^2 := by
  have e : (Vᴴ * V) y x = star ((Vᴴ * V) x y) := by
    change _ = ((Vᴴ * V)ᴴ) y x
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc _ (unitColumn V x)ᴴ,
    unit_cross,unit_cross,e]
  generalize (Vᴴ * V) x y = z
  simp [trace,Matrix.mul_apply,Complex.sq_norm,Complex.normSq_apply]

theorem scalar_eigen {u : Fin d → ℂ} (hu : u ≠ 0) (hw : 0 ≤ w) (hl : w ≤ 1) (ha : 0 < a)
    (h : ((w:ℂ) • P) *ᵥ u = (a:ℂ) • u) :
    ∃ l : ℝ, a ≤ l ∧ P *ᵥ u = (l:ℂ) • u := by
  have h0 : w ≠ 0 := by
    intro e
    rw [e,Complex.ofReal_zero,zero_smul,zero_mulVec] at h
    exact (smul_ne_zero (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0) hu) h.symm
  refine ⟨a/w,(le_div_iff₀ (lt_of_le_of_ne hw (Ne.symm h0))).mpr
    (mul_le_of_le_one_right ha.le hl),?_⟩
  rw [Matrix.smul_mulVec] at h
  have e := congrArg (fun v => (w:ℂ)⁻¹ • v) h
  simp only [inv_smul_smul₀ (by exact_mod_cast h0 : (w:ℂ) ≠ 0),smul_smul] at e
  rw [e,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

theorem eigen_subprojection {U : Matrix (Fin d) Unit ℂ} (hu : Uᴴ * U = 1)
    (hp : P.PosSemidef) (ha : 0 < a)
    (h : P *ᵥ (fun i => U i ()) = (a:ℂ) • (fun i => U i ())) (s : ℝ) :
    (ZeroInterDuality.matPosRpow P s - ((a^s:ℝ):ℂ) • (U * Uᴴ)).PosSemidef := by
  let R := U * Uᴴ
  let B := ZeroInterDuality.matPosRpow P s
  let b : ℂ := (a^s:ℝ)
  have hr : Rᴴ = R := by simp [R]
  have idm : R*R = R := by
    unfold R
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U,hu,Matrix.mul_one]
  have hb : B.PosSemidef := raised_positive hp.isHermitian s
  have he : B * U = b • U := by
    ext i j
    cases j
    exact congrFun (positive_power_eigen hp.isHermitian h ha s) i
  have he' : B * R = b • R := by
    unfold R
    rw [← Matrix.mul_assoc,he,Matrix.smul_mul]
  have he'' : R * B = b • R := by
    have l := congrArg Matrix.conjTranspose he'
    rw [conjTranspose_mul,hr,hb.isHermitian.eq,conjTranspose_smul,hr] at l
    simpa [b] using l
  have g := hb.conjTranspose_mul_mul_same (1-R)
  rw [conjTranspose_sub,conjTranspose_one,hr,Matrix.sub_mul,Matrix.one_mul,he'',
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he',Matrix.smul_mul,idm,sub_self,sub_zero] at g
  exact g

end MultipleDecisions
