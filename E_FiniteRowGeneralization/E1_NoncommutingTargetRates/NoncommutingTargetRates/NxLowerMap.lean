import NxLowerEntry

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q I A B O : Type} [Fintype D] [Fintype U] [Fintype Q] 
    [DecidableEq D] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq O]

omit [DecidableEq I] [DecidableEq O] [Fintype O] in
theorem lower_sandwich (L : Matrix O I ℂ) (X Y : Sq I) (h : X ≤ Y) :
    L * X * Lᴴ ≤ L * Y * Lᴴ := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same L
  rw [Matrix.mul_sub,Matrix.sub_mul] at hp
  exact sub_nonneg.mp hp.nonneg

theorem lower_pre_choi (J : CPTPMap I A) (T : Sq A →ₗ[ℂ] Sq B) :
    choiOnPairs (T.comp J.toLinearMap) =
      ∑ k, ((J.kraus k)ᵀ ⊗ₖ (1:Sq B)) * choiOnPairs T * ((J.kraus k)ᵀ ⊗ₖ (1:Sq B))ᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change T (∑ k, J.kraus k * single a b (1:ℂ) * (J.kraus k)ᴴ) x y = _
  rw [map_sum,Matrix.sum_apply,Matrix.sum_apply]
  exact sum_congr rfl fun k _ => (lower_pre_entry (J.kraus k) T a b x y).symm

theorem lower_pre (J : CPTPMap I A) (T : Sq A →ₗ[ℂ] Sq B) {P : Sq B} {p : ℝ}
    (hl : p • ((1:Sq A) ⊗ₖ P) ≤ choiOnPairs T) :
    p • ((1:Sq I) ⊗ₖ P) ≤ choiOnPairs (T.comp J.toLinearMap) := by
  have hs : (ResetTrace A P).comp J.toLinearMap = ResetTrace I P := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.comp_apply,reset_apply,reset_apply,(kraus_channel J).1.2 X]
  rw [← reset_choi,← hs,lower_pre_choi,lower_pre_choi,smul_sum,reset_choi]
  apply sum_le_sum
  intro k _
  have hh := lower_sandwich ((J.kraus k)ᵀ ⊗ₖ (1:Sq B)) _ _ hl
  rwa [Matrix.mul_smul,Matrix.smul_mul] at hh

omit [Fintype O] [DecidableEq O] [DecidableEq B] in
theorem lower_post (K : Matrix O B ℂ) (T : Sq A →ₗ[ℂ] Sq B) (F : Sq A →ₗ[ℂ] Sq O)
    {P : Sq B} {p : ℝ} (hl : p • ((1:Sq A) ⊗ₖ P) ≤ choiOnPairs T)
    (he : ∀ X, F X = K * T X * Kᴴ) :
    p • ((1:Sq A) ⊗ₖ (K * P * Kᴴ)) ≤ choiOnPairs F := by
  have hc : ((1:Sq A) ⊗ₖ K) * choiOnPairs T * ((1:Sq A) ⊗ₖ K)ᴴ = choiOnPairs F := by
    ext ⟨a,x⟩ ⟨b,y⟩
    rw [lower_post_entry]
    change _ = F (single a b 1) x y
    rw [he]
  have hh := lower_sandwich ((1:Sq A) ⊗ₖ K) _ _ hl
  rwa [hc,Matrix.mul_smul,Matrix.smul_mul,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul] at hh

end NoncommutingTargetRates
