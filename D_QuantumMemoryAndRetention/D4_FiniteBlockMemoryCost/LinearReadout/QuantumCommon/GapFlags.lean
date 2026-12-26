import QuantumCommon.GapFaithful

/-! A common qubit block and two disjoint one-dimensional flags. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

def gapHalf (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :=
  (1/2 : ℂ) • X i

private def flagEmbed : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1,0; 0,1; 0,0; 0,0]

private def flagProj (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal (fun j => if j.val = i.val + 2 then 1 else 0)

/-- Half of the mass remains on a common qubit. Row zero has a flag on
the third coordinate, and row one on the fourth. -/
def gapFlags (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :=
  flagEmbed * gapHalf X i * flagEmbedᴴ + (1/2 : ℂ) • flagProj i

private theorem flag_isometry : flagEmbedᴴ * flagEmbed = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [flagEmbed, Fin.sum_univ_succ, Matrix.one_apply]

private theorem flag_partition : flagEmbed * flagEmbedᴴ + flagProj 0 + flagProj 1 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [flagEmbed, flagProj, Fin.sum_univ_two, diagonal_apply, Matrix.one_apply]

private theorem flag_perp (i : Fin 2) : flagProj i * flagEmbed = 0 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [flagProj, diagonal_mul, flagEmbed]

private theorem flag_half_pos : 0 < (1/2 : ℂ) := by norm_num [Complex.pos_iff]

private theorem flag_half_pd (hx : ∀ i, (X i).PosDef) (i : Fin 2) :
    (gapHalf X i).PosDef := (hx i).smul flag_half_pos

private theorem flags_psd (hx : ∀ i, (X i).PosDef) (i : Fin 2) :
    (gapFlags X i).PosSemidef := by
  have hf : (flagProj i).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    change (0:ℂ) ≤ if j.val = i.val + 2 then 1 else 0
    split <;> simp
  exact ((flag_half_pd hx i).posSemidef.mul_mul_conjTranspose_same flagEmbed).add
    (hf.smul flag_half_pos.le)

theorem gap_flags_state (hx : ∀ i, (X i).PosDef) (ht : ∀ i, (X i).trace = 1) (i : Fin 2) :
    IsQuantumState (gapFlags X i) := by
  have htr : (flagProj i).trace = 1 := by
    fin_cases i <;> norm_num [flagProj, trace_diagonal, Fin.sum_univ_succ] <;> decide
  refine ⟨flags_psd hx i,?_⟩
  rw [gapFlags, trace_add, trace_mul_comm, ← Matrix.mul_assoc, flag_isometry,
    Matrix.one_mul, gapHalf, trace_smul, ht, trace_smul, htr]
  norm_num

private theorem flag_other (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin 2} (h : i ≠ j) : flagProj i * gapFlags X j = 0 := by
  have hh : flagProj i * flagProj j = 0 := by
    unfold flagProj
    rw [diagonal_mul_diagonal]
    ext a b
    fin_cases i <;> fin_cases j <;> first | contradiction |
      fin_cases a <;> norm_num [diagonal_apply]
  rw [gapFlags, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    flag_perp, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_smul, hh, smul_zero, add_zero]

theorem gap_flags_separate (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    {i j : Fin 2} (h : i ≠ j) :
    ¬ LinearMap.range (gapFlags X i).mulVecLin ≤ LinearMap.range (gapFlags X j).mulVecLin := by
  intro hh
  have hz : flagProj i * gapFlags X i = 0 := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y, hy⟩ := hh (LinearMap.mem_range_self (gapFlags X i).mulVecLin x)
    rw [mulVecLin_apply, mulVecLin_apply] at hy
    rw [← mulVec_mulVec, ← hy, mulVec_mulVec, flag_other X h, zero_mulVec, zero_mulVec]
  rw [gapFlags, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, flag_perp,
    Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.mul_smul] at hz
  have hz' := congrArg Matrix.trace hz
  rw [trace_smul, flagProj, diagonal_mul_diagonal, trace_diagonal, trace_zero] at hz'
  fin_cases i <;> norm_num [Fin.sum_univ_succ] at hz'

theorem gap_flags_short (hx : ∀ i, (X i).PosDef) :
    shortPair (gapFlags X) (gapHalf X) := by
  have hi (i) := (Matrix.isUnit_iff_isUnit_det _).mp (flag_half_pd hx i).isUnit
  let F := fun i => flagEmbed * (gapHalf X i)⁻¹
  have he (i) : gapFlags X i * flagEmbed = flagEmbed * gapHalf X i := by
    rw [gapFlags, Matrix.add_mul, Matrix.mul_assoc, flag_isometry, Matrix.mul_one,
      Matrix.smul_mul, flag_perp, smul_zero, add_zero]
  have hf (i) : gapFlags X i * F i = flagEmbed := by
    unfold F
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hi i), Matrix.mul_one]
  have hw (x) (h : ∀ i, ∃ z, gapFlags X i *ᵥ z = x) :
      flagEmbed *ᵥ (flagEmbedᴴ *ᵥ x) = x := by
    have hz {i j : Fin 2} (hij : i ≠ j) : flagProj i *ᵥ x = 0 := by
      obtain ⟨z, hz⟩ := h j
      rw [← hz, mulVec_mulVec, flag_other X hij, zero_mulVec]
    have h0 := congrArg (fun A => A *ᵥ x) flag_partition
    simpa only [add_mulVec, hz (by decide : (0 : Fin 2) ≠ 1),
      hz (by decide : (1 : Fin 2) ≠ 0), add_zero, one_mulVec, mulVec_mulVec] using h0
  have hback : (fun i => (flagEmbedᴴ * F i)⁻¹) = gapHalf X := by
    funext i
    unfold F
    rw [← Matrix.mul_assoc, flag_isometry, Matrix.one_mul, nonsing_inv_nonsing_inv _ (hi i)]
  rw [← hback]
  exact short_pair_of_solution (flags_psd hx) flag_isometry hf hw

theorem gap_half_noncommuting (hne : X 0 * X 1 ≠ X 1 * X 0) :
    gapHalf X 0 * gapHalf X 1 ≠ gapHalf X 1 * gapHalf X 0 := by
  intro h
  simp only [gapHalf, Matrix.smul_mul, Matrix.mul_smul] at h
  exact hne (smul_right_injective _ flag_half_pos.ne' (smul_right_injective _ flag_half_pos.ne' h))

end QuantumCommon
