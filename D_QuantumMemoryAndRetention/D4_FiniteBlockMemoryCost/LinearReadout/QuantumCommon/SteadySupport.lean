import QuantumCommon.GapRange
import QuantumCommon.SteadyMarginal

/-! A stationary marginal determines a subspace preserved by each branch. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {b : ℕ} {ω : Matrix (Fin b) (Fin b) ℂ}

/-- The support of a state has positive dimension and carries a faithful compression. -/
theorem steady_frame (hω : IsQuantumState ω) :
    ∃ r : ℕ, 0 < r ∧ ∃ J : Matrix (Fin b) (Fin r) ℂ,
      Jᴴ * J = 1 ∧ (Jᴴ * ω * J).PosDef ∧ J * Jᴴ * ω = ω := by
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hω.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  obtain ⟨r,J,R,hj,he,hr⟩ := gap_range Aᴴ
  have hA : A = Rᴴ * Jᴴ := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_mul] using
      congrArg Matrix.conjTranspose he
  have hw : ω = J * (R * Rᴴ) * Jᴴ := by
    rw [ha, he, hA]
    simp only [Matrix.mul_assoc]
  have hp : 0 < r := by
    by_contra! h
    have h0 : r = 0 := by omega
    subst r
    have hz : J = 0 := by ext i j; exact Fin.elim0 j
    have ht := hω.2
    rw [hw, hz, Matrix.zero_mul, Matrix.zero_mul, trace_zero] at ht
    exact zero_ne_one ht
  refine ⟨r,hp,J,hj,?_,?_⟩
  · rw [hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hj, Matrix.one_mul,
      Matrix.mul_assoc, hj, Matrix.mul_one]
    simpa only [Matrix.mul_one] using hr 1 Matrix.PosDef.one
  · rw [hw]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc J Jᴴ J, hj, Matrix.mul_one]

omit [DecidableEq E] in
private theorem steady_null {P : Matrix F F ℂ} (hp : P.PosDef) (B : Matrix E F ℂ)
    (hz : (B * P * Bᴴ).trace.re = 0) : B = 0 := by
  have hps := hp.posSemidef.mul_mul_conjTranspose_same B
  have ht : (B * P * Bᴴ).trace = 0 := Complex.ext hz (posSemidef_trace_im_zero hps)
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  have he : B * P * Bᴴ = (A * Bᴴ)ᴴ * (A * Bᴴ) := by
    rw [ha,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [he, trace_conjTranspose_mul_self_eq_zero_iff] at ht
  have h0 : P * Bᴴ = 0 := by rw [ha, Matrix.mul_assoc, ht, Matrix.mul_zero]
  have h1 := congrArg (fun Z => P⁻¹ * Z) h0
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    hp.isUnit), Matrix.one_mul, Matrix.mul_zero] at h1
  simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
    congrArg Matrix.conjTranspose h1

private theorem steady_sum {T : Type} [Fintype T] [DecidableEq T]
    (Φ : CPTPMap F E) (U : Matrix F T ℂ) (Q : Matrix E E ℂ) {P : Matrix T T ℂ}
    (hp : P.PosDef) (hz : (Q * Φ.apply (U * P * Uᴴ) * Qᴴ).trace = 0) (j : Fin Φ.krausLen) :
    Q * Φ.kraus j * U = 0 := by
  let B := fun i => Q * Φ.kraus i * U
  have ht : ∑ i, (B i * P * (B i)ᴴ).trace.re = 0 := by
    rw [← Complex.re_sum, ← trace_sum, ← Complex.zero_re, ← hz,
      CPTPMap.apply, CPMap.apply, Matrix.mul_sum, Matrix.sum_mul]
    simp only [B,conjTranspose_mul,Matrix.mul_assoc]
  exact steady_null hp (B j) ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => posSemidef_trace_re_nonneg
      (hp.posSemidef.mul_mul_conjTranspose_same (B i)))).mp ht j (Finset.mem_univ _))

/-- If the second marginal is stationary for a faithful first input, no branch
can leave the support of the second input. -/
theorem steady_support (Φ : CPTPMap (F × Fin b) (E × Fin b))
    {ρ : Matrix F F ℂ} (hρ : ρ.PosDef) (hω : IsQuantumState ω)
    (hfix : auxMarginal (Φ.apply (ρ ⊗ₖ ω)) = ω) :
    ∃ r : ℕ, 0 < r ∧ ∃ J : Matrix (Fin b) (Fin r) ℂ,
      Jᴴ * J = 1 ∧ (Jᴴ * ω * J).PosDef ∧ J * Jᴴ * ω = ω ∧
      ∀ j, let V := (1 : Matrix E E ℂ) ⊗ₖ J
           V * Vᴴ * Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J) =
             Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J) := by
  obtain ⟨r,hr,J,hj,hp,hw⟩ := steady_frame hω
  refine ⟨r,hr,J,hj,hp,hw,?_⟩
  let U := (1 : Matrix F F ℂ) ⊗ₖ J
  let V := (1 : Matrix E E ℂ) ⊗ₖ J
  let Q := 1 - J * Jᴴ
  let T := (1 : Matrix E E ℂ) ⊗ₖ Q
  have hw' : ω * (J * Jᴴ) = ω := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hω.1.isHermitian.eq] using
      congrArg Matrix.conjTranspose hw
  have he : J * (Jᴴ * ω * J) * Jᴴ = ω := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.mul_assoc, hw']
  have hu : U * (ρ ⊗ₖ (Jᴴ * ω * J)) * Uᴴ = ρ ⊗ₖ ω := by
    unfold U
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, he]
  have hq : Q * ω = 0 := by unfold Q; rw [Matrix.sub_mul, Matrix.one_mul, hw, sub_self]
  have ht : Tᴴ * T = (1 : Matrix E E ℂ) ⊗ₖ (Qᴴ * Q) := by
    unfold T
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have hz : (T * Φ.apply (U * (ρ ⊗ₖ (Jᴴ * ω * J)) * Uᴴ) * Tᴴ).trace = 0 := by
    rw [hu, trace_mul_comm, ← Matrix.mul_assoc, ht, ← aux_trace_mul, hfix,
      Matrix.mul_assoc, hq, Matrix.mul_zero, trace_zero]
  have hsum : T + V * Vᴴ = 1 := by
    unfold V T Q
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.kronecker_add, sub_add_cancel, one_kronecker_one]
  intro j
  have h0 := steady_sum Φ U T (hρ.kronecker hp) hz j
  have h1 := congrArg (fun A => A * Φ.kraus j * U) hsum
  simpa only [Matrix.add_mul, h0, zero_add, Matrix.one_mul] using h1

end QuantumCommon
