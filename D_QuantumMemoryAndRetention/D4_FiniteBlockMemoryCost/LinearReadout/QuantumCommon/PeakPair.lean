import QuantumCommon.PairedPeak

noncomputable section
namespace QuantumCommon

open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder MatrixOrder

variable {d a : ℕ} {A P E : Matrix (Fin d) (Fin d) ℂ} {B Q : Matrix (Fin a) (Fin a) ℂ}

/-- A nonzero projection onto the entire fixed space of a normalized positive
contraction representing A. -/
def isPeakOf (A P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsOrthProj P ∧ P ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∃ C : Matrix (Fin d) (Fin d) ℂ,
    A = c • C ∧ capturesTop C P ∧ C * P = P

theorem peak_exists [NeZero d] (ha : A.PosSemidef) (hna : A ≠ 0) :
    ∃ P, isPeakOf A P := by
  obtain ⟨m, hm, U, c, C, hu, hc, hA, ht, hCU⟩ := positive_peak ha hna
  refine ⟨U * Uᴴ, ⟨?_, ?_⟩, ?_, c, hc, C, hA, ht, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
  · intro hz
    have hh : U * Uᴴ * U = U := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [hz, Matrix.zero_mul] at hh
    have h := congrArg (fun Z : Matrix (Fin m) (Fin m) ℂ => Z ⟨0, hm⟩ ⟨0, hm⟩) hu
    simp [← hh] at h
  · rw [← Matrix.mul_assoc, hCU]

/-- Commuting with a Hermitian contraction preserves its full top space in
both directions, even when the intertwiner is not Hermitian. -/
theorem peak_fixed_commute {ι : Type} [Fintype ι] [DecidableEq ι]
    {X R K : Matrix ι ι ℂ} (ht : capturesTop X R) (hr : R.IsHermitian)
    (hx : X * R = R) (hk : K * X = X * K) : K * R = R * K := by
  have stable (T : Matrix ι ι ℂ) (h : T * X = X * T) : R * (T * R) = T * R := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    apply ht.2.2
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hx]
  have hk' : Kᴴ * X = X * Kᴴ := by
    simpa only [conjTranspose_mul, ht.1.isHermitian.eq] using
      congrArg Matrix.conjTranspose hk.symm
  have h := congrArg Matrix.conjTranspose (stable Kᴴ hk')
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hr.eq,
    Matrix.mul_assoc] at h
  exact (stable K hk).symm.trans h

theorem peak_commute (ha : isPeakOf A P) (hb : isPeakOf B Q)
    (K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ)
    (hk : K * (A ⊗ₖ B) = (A ⊗ₖ B) * K) : K * (P ⊗ₖ Q) = (P ⊗ₖ Q) * K := by
  obtain ⟨hp, _, c, hc, C, hA, ht, hCP⟩ := ha
  obtain ⟨hq, _, f, hf, F, hB, hu, hFQ⟩ := hb
  apply peak_fixed_commute (top_product ht hu)
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, hp.1.eq, hq.1.eq]
  · rw [← mul_kronecker_mul, hCP, hFQ]
  · have hs : A ⊗ₖ B = (c * f) • (C ⊗ₖ F) := by
      rw [hA, hB]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      ring
    rw [hs, Matrix.mul_smul, Matrix.smul_mul] at hk
    simpa only [inv_smul_smul₀ (mul_ne_zero hc hf)] using
      congrArg (fun M => (c * f)⁻¹ • M) hk

theorem peak_support (ha : A.PosSemidef) (hp : isPeakOf A P)
    (he : IsOrthProj E) (hs : E * A = A) :
    E * P = P ∧ P.rank ≤ E.rank ∧ (P.rank = E.rank → ∃ c : ℂ, A = c • E) := by
  obtain ⟨hP, _, c, hc, C, hA, _, hCP⟩ := hp
  have hap : A * P = c • P := by rw [hA, Matrix.smul_mul, hCP]
  have hep : E * P = P := by
    have hh : E * (c • P) = c • P := by rw [← hap, ← Matrix.mul_assoc, hs]
    rw [Matrix.mul_smul] at hh
    simpa only [inv_smul_smul₀ hc] using congrArg (fun M => c⁻¹ • M) hh
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.range E.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨P *ᵥ x, by rw [Matrix.mulVecLin_apply, mulVec_mulVec, hep]; rfl⟩
  refine ⟨hep, Submodule.finrank_mono hle, ?_⟩
  intro heq
  have hr := Submodule.eq_of_le_of_finrank_eq hle heq
  have hpe : P * E = E := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨z, hz⟩ := show E *ᵥ Pi.single i (1 : ℂ) ∈ LinearMap.range P.mulVecLin by
      rw [hr]
      exact ⟨_, rfl⟩
    rw [Matrix.mulVecLin_apply] at hz
    rw [← Matrix.mulVec_mulVec, ← hz, Matrix.mulVec_mulVec, hP.2]
  have hpe' : P * E = P := by
    simpa only [conjTranspose_mul, hP.1.eq, he.1.eq] using congrArg Matrix.conjTranspose hep
  have hae : A * E = A := by
    simpa only [conjTranspose_mul, ha.isHermitian.eq, he.1.eq] using
      congrArg Matrix.conjTranspose hs
  rw [hpe'.symm.trans hpe, hae] at hap
  exact ⟨c, hap⟩

theorem peak_pair [NeZero d] [NeZero a] (ha : A.PosSemidef) (hna : A ≠ 0)
    (hb : B.PosSemidef) (hnb : B ≠ 0) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, ∃ Q : Matrix (Fin a) (Fin a) ℂ,
      IsOrthProj P ∧ P ≠ 0 ∧ IsOrthProj Q ∧ Q ≠ 0 ∧
      (∀ K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ,
        K * (A ⊗ₖ B) = (A ⊗ₖ B) * K → K * (P ⊗ₖ Q) = (P ⊗ₖ Q) * K) ∧
      ∀ E : Matrix (Fin d) (Fin d) ℂ, IsOrthProj E → E * A = A →
        E * P = P ∧ P.rank ≤ E.rank ∧ (P.rank = E.rank → ∃ c : ℂ, A = c • E) := by
  obtain ⟨P, hp⟩ := peak_exists ha hna
  obtain ⟨Q, hq⟩ := peak_exists hb hnb
  exact ⟨P, Q, hp.1, hp.2.1, hq.1, hq.2.1, peak_commute hp hq,
    fun _ he hs => peak_support ha hp he hs⟩

end QuantumCommon
