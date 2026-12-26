import SharedTrace
import CommonCutoff

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {H J I : Type} [Fintype H] [DecidableEq H] [Fintype J] [Fintype I] [LinearOrder I]
    {d n : ℕ} {X : I → Mat (Fin d)} {C r t : ℝ}

theorem range_state (W : Matrix H J ℂ) (hw : W ≠ 0) :
    ∃ P : Mat H, IsQuantumState P ∧ ∀ T : Mat H,
      T.IsHermitian → T*T = T → T*W = W → (T-P).PosSemidef := by
  let A := W * Wᴴ
  have ha : A.PosSemidef := posSemidef_self_mul_conjTranspose W
  have h : A.trace.re ≠ 0 := by
    intro e
    have hz : A.trace = 0 := Complex.ext e (posSemidef_trace_im_zero ha)
    exact hw (self_mul_conjTranspose_eq_zero.mp (ha.trace_eq_zero_iff.mp hz))
  let P := ((A.trace.re⁻¹:ℝ):ℂ) • A
  have hp : IsQuantumState P := by
    constructor
    · apply ha.smul
      exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (posSemidef_trace_re_nonneg ha),rfl⟩
    have e : (A.trace.re:ℂ) = A.trace := Complex.ext rfl (posSemidef_trace_im_zero ha).symm
    unfold P
    rw [trace_smul,smul_eq_mul,Complex.ofReal_inv,e]
    exact inv_mul_cancel₀ (fun hz => h (by rw [hz]; rfl))
  refine ⟨P,hp,fun T herm idm fix => ?_⟩
  have left : T * P = P := by
    unfold P A
    rw [Matrix.mul_smul,← Matrix.mul_assoc,fix]
  have right : P * T = P := by
    have a := congrArg Matrix.conjTranspose left
    rwa [conjTranspose_mul,hp.1.isHermitian.eq,herm.eq] at a
  have a : (1-P).PosSemidef := psd_le_one_of_trace_re_le_one hp.1 (by rw [hp.2]; simp)
  have b := a.conjTranspose_mul_mul_same T
  rwa [herm.eq,Matrix.mul_sub,Matrix.mul_one,left,Matrix.sub_mul,idm,right] at b

theorem retained_shared (hx : ∀ i, IsQuantumState (X i)) {w : I → ℝ} (hw : prior w)
    (ht : 0 < t) (i : I) {P : Mat (Fin d)}
    (hp : (retainedProjector hx w t i - P).PosSemidef) :
    (X i - (t:ℂ) • P).PosSemidef := by
  have a := retained_dominated hx w ht zero_lt_one (one_mul t).le zero_lt_one i
    (prior_at_most_one hw i)
  rw [matPosRpow_one_eq_self (spectral_positive (hx i).1),Real.rpow_one] at a
  have b := a.add (hp.smul (show (0:ℂ) ≤ (t:ℂ) from Complex.nonneg_iff.mpr ⟨ht.le,rfl⟩))
  rwa [smul_sub,sub_add_sub_cancel] at b

theorem shared_zero (hf : ∀ i, BlockDiagMemory.IsFaithfulState (X i)) (F : WordFold d n)
    {w : I → ℝ} (hw : prior w) (s : Fin 3 → I)
    (h : ∀ Z : Mat (Fin F.size), (∀ i, (foldedRows F X (s i) - Z).PosSemidef) →
      Z.trace.re ≤ exp (-r*n)) (ht : exp (-r*n) < t)
    (W : Matrix (Fin F.size) J ℂ)
    (he : ∀ i, retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t (s i) * W = W) :
    W = 0 := by
  by_contra hW
  obtain ⟨P,hp,k⟩ := range_state W hW
  let hx := folded_states F (fun i => (hf i).isQuantumState)
  have a := h ((t:ℂ) • P) (fun i => retained_shared hx hw ((exp_pos _).trans ht) (s i)
    (k _ (retained_positive hx w t (s i)).isHermitian
      (group_idempotent (source_grouped (basis_normal hx) (rowLevels hx w) t) (s i)) (he i)))
  rw [trace_smul,hp.2,smul_eq_mul,mul_one,Complex.ofReal_re] at a
  exact not_le.mpr ht a

end MultipleDecisions
