import QuantumSpectral.TensorMomentContract
import QuantumSpectral.GroupsProjection

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {G M T : Space d} {a r c : ℝ}


/-- Arbitrary nonnegative radius, including the zero-dimensional case. -/
theorem split_op_le (pt : T.PosSemidef) (hc : 0 ≤ c) :
    opNorm T ≤ c ↔ T ≤ c • (1 : Space d) := by
  by_cases hd : 0 < d
  · let pm := moment_isPSD pt
    let U : Space d := pm.1.eigenvectorUnitary
    let ev := pm.1.eigenvalues
    have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pm.1.eigenvectorUnitary
    have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pm.1.eigenvectorUnitary
    have diag : T = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pm.1
    have square : T * Tᴴ = U * diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [pt.isHermitian.eq,diag,group_conjugate hu]
      simp only [Complex.ofReal_mul,pow_two]
    let R := diagonal (fun i => (c:ℂ) - (ev i : ℂ))
    have eq : c • (1 : Space d) - T = U * R * Uᴴ := by
      have e : R = c • (1 : Space d) - diagonal (fun i => (ev i : ℂ)) := by
        ext i j
        by_cases h : i = j
        · subst j; simp [R,Complex.real_smul]
        · simp [R,h]
      rw [e,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
        Matrix.smul_mul,hv,← diag]
    rw [← sq_le_sq₀ (opNorm_nonneg T) hc,
      opNorm_sq_eq_of_unitary_diag hd T hu hv (fun i => ev i ^ 2) (fun i => sq_nonneg _) square,
      Matrix.le_iff,eq]
    constructor
    · intro h
      apply PosSemidef.mul_mul_conjTranspose_same
      apply PosSemidef.diagonal
      intro i
      apply sub_nonneg.mpr
      have k := (sq_le_sq₀ (pm.eigenvalues_nonneg i) hc).mp
        ((Finset.le_sup' (fun i => ev i ^ 2) (Finset.mem_univ i)).trans h)
      exact Complex.le_def.mpr ⟨k,rfl⟩
    · intro h
      refine Finset.sup'_le _ _ ?_
      intro i _
      have a := h.conjTranspose_mul_mul_same U
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at a
      have k : 0 ≤ R i i := a.diag_nonneg
      rw [show R i i = (c:ℂ) - (ev i : ℂ) from diagonal_apply_eq _ _,sub_nonneg] at k
      exact (sq_le_sq₀ (pm.eigenvalues_nonneg i) hc).mpr (Complex.le_def.mp k).1
  · have dz : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    simp only [opNorm,hd,↓reduceDIte]
    exact iff_of_true hc (le_of_eq (Subsingleton.elim _ _))

theorem split_op_pos (pt : T.PosSemidef) (hne : T ≠ 0) : 0 < opNorm T := by
  apply lt_of_not_ge
  intro h
  have u := (split_op_le pt (le_refl 0)).mp h
  rw [zero_smul] at u
  exact hne (le_antisymm u pt.nonneg)

theorem split_trace_support (pg : G.PosSemidef) (pm : M.PosSemidef) (le : M ≤ G) :
    matPosRpow G 0 * M = M := by
  obtain ⟨X,rfl⟩ := gram_root pm
  obtain ⟨Y,eq,_⟩ := (moment_contract_iff pg X).mp le
  rw [eq,← Matrix.mul_assoc,← Matrix.mul_assoc,matPosRpow_mul_matPosRpow pg.isHermitian,zero_add]

theorem split_power_unit (pg : G.PosSemidef) (pm : M.PosSemidef) :
    M ≤ G ↔ matPosRpow G 0 * M = M ∧ tilt G M 1 ≤ 1 := by
  have gh := pg.isHermitian
  constructor
  · intro le
    refine ⟨split_trace_support pg pm le,?_⟩
    have p := (Matrix.le_iff.mp le).mul_mul_conjTranspose_same (matPosRpow G (-1/2))
    rw [(isPSD_matPosRpow gh _).1.eq,Matrix.mul_sub,Matrix.sub_mul] at p
    have e : matPosRpow G (-1/2) * G * matPosRpow G (-1/2) = supportProj G := by
      conv_lhs => lhs; rhs; rw [← matPosRpow_one_eq_self (moment_isPSD pg)]
      rw [matPosRpow_mul_matPosRpow gh,matPosRpow_mul_matPosRpow gh,
        show (-1:ℝ)/2 + 1 + -1/2 = 0 by ring]
      rfl
    rw [e] at p
    apply (Matrix.le_iff.mpr p).trans
    rw [Matrix.le_iff]
    have a := posSemidef_self_mul_conjTranspose (1-supportProj G)
    simpa only [Matrix.conjTranspose_sub,conjTranspose_one,(supportProj_isHermitian gh).eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,
      supportProj_idem gh,sub_self,sub_zero,zero_sub] using a
  · rintro ⟨sup,le⟩
    have rev : M * matPosRpow G 0 = M := by
      simpa only [conjTranspose_mul,(isPSD_matPosRpow gh _).1.eq,pm.isHermitian.eq] using
        congrArg Matrix.conjTranspose sup
    have p := (Matrix.le_iff.mp le).mul_mul_conjTranspose_same (matPosRpow G (1/2))
    have recov : matPosRpow G (1/2) * tilt G M 1 * matPosRpow G (1/2) = M := by
      unfold tilt
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,matPosRpow_mul_matPosRpow gh,
        Matrix.mul_assoc _ (matPosRpow G (-1/2)),matPosRpow_mul_matPosRpow gh,
        show (1:ℝ)/2 + -1/2 = 0 by ring,show (-1:ℝ)/2 + 1/2 = 0 by ring,sup,rev]
    rw [(isPSD_matPosRpow gh _).1.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      matPosRpow_mul_matPosRpow gh,add_halves,matPosRpow_one_eq_self (moment_isPSD pg),recov] at p
    exact Matrix.le_iff.mpr p

end QuantumSpectral
