import SupportRateNormalize

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : Fin 2 → Sq D}

theorem contact_product (hk : ∀ i, IsQuantumState (K i)) (hn : K 0 * K 1 ≠ 0) :
    binFlagProj (K 0) * binFlagProj (K 1) ≠ 0 := by
  have h : K 0 * binFlagProj (K 0) = K 0 := by
    simpa only [conjTranspose_mul, (hk 0).1.1.eq, (binFlagProj_effect (K 0)).1.1.eq]
      using congrArg Matrix.conjTranspose (binFlagProj_fix (K 0))
  intro e
  have t := congrArg (fun A => K 0 * A * K 1) e
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, binFlagProj_fix, Matrix.mul_zero,
    Matrix.zero_mul] at t
  exact hn t

theorem contact_lift {A L : Sq D} {U : Matrix F D ℂ}
    (hu : Uᴴ * U = 1) (h : binFlagProj L * A = A) :
    binFlagProj (U * L * Uᴴ) * (U * A) = U * A := by
  obtain ⟨R, hr⟩ := binFlagProj_factor L
  have k : U * A = (U * L * Uᴴ) * (U * R * A) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * L) Uᴴ, hu,
      Matrix.mul_one, Matrix.mul_assoc U L R, ← hr, Matrix.mul_assoc, h]
  rw [k, ← Matrix.mul_assoc, binFlagProj_fix]

theorem contact_hit {t : ℝ} {E : Sq D} {U V : Matrix F D ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (he : E ≠ 0)
    (G : Sq D) (g : G = t • (binFlagProj (K 0) * binFlagProj (K 1)))
    (f : Gᴴ * G * E = E) (c : U * (G * E) = V * E) :
    HasMeet (binaryRows (U * K 0 * Uᴴ) (V * K 1 * Vᴴ)) := by
  have l : binFlagProj (K 0) * G = G := by
    rw [g, Matrix.mul_smul, ← Matrix.mul_assoc, binFlagProj, arcOrbitProj_idem]
  have r : binFlagProj (K 1) * Gᴴ = Gᴴ := by
    rw [g, conjTranspose_smul, conjTranspose_mul, (binFlagProj_effect (K 1)).1.1.eq,
      Matrix.mul_smul, ← Matrix.mul_assoc, binFlagProj, arcOrbitProj_idem]
  have z : binFlagProj (K 1) * E = E := by
    calc
      _ = binFlagProj (K 1) * (Gᴴ * G * E) := by rw [f]
      _ = E := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, r, f]
  have h₀ := contact_lift (L := K 0) (A := G * E) hu (by rw [← Matrix.mul_assoc, l])
  have h₁ := contact_lift hv z
  rw [c] at h₀
  have nn : ∃ x : D → ℂ, (V * E) *ᵥ x ≠ 0 := by
    by_contra! bad
    have n : V * E = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [bad, Matrix.zero_mulVec]
    have a := congrArg (Vᴴ * ·) n
    rw [← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_zero] at a
    exact he a
  obtain ⟨x, hx⟩ := nn
  refine ⟨(V * E) *ᵥ x, hx, ?_, ?_⟩
  · change binFlagProj (U * K 0 * Uᴴ) *ᵥ ((V * E) *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, h₀]
  · change binFlagProj (V * K 1 * Vᴴ) *ᵥ ((V * E) *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, h₁]

theorem normalized_frames (hk : ∀ i, IsQuantumState (K i)) (hn : K 0 * K 1 ≠ 0) :
    ∃ (U : Fin 2 → Matrix (D ⊕ D) D ℂ) (t : ℝ), 0 < t ∧
      (∀ i, (U i)ᴴ * U i = 1) ∧
      (U 0)ᴴ * U 1 = t • (binFlagProj (K 0) * binFlagProj (K 1)) ∧
      HasMeet (fun i => U i * K i * (U i)ᴴ) := by
  obtain ⟨t, E, A, B, ht, he, ha, hb, e, f, c⟩ := contact_frames (contact_product hk hn)
  refine ⟨![A, B], t, ht, ?_, e, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · exact contact_hit (K := K) (t := t) ha hb he _ rfl f c

end ArcRates
#print axioms ArcRates.contact_product
#print axioms ArcRates.contact_lift
#print axioms ArcRates.contact_hit
#print axioms ArcRates.normalized_frames
