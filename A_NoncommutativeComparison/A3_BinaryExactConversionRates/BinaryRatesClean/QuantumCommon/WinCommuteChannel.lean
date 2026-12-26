import QuantumCommon.WinBase

/-! Projection, discarding the auxiliary system and completing the trace.
    The completing branch has zero weight on the anchor. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq U] [DecidableEq V] [DecidableEq W]
  {A : Sq U} {B : Sq V} {S D R : Sq W} {c : ℂ}

theorem winCommute_contraction (V : Type) [DecidableEq V] [Fintype V] (S : Sq W) :
    let K := (1 : Sq V) ⊗ₖ binFlagProj S
    (1 - K * Kᴴ).PosSemidef := by
  intro K
  have hp := (binFlagProj_effect S).1.1.eq
  have hi : binFlagProj S * binFlagProj S = binFlagProj S := arcOrbitProj_idem _
  have he : 1 - K * Kᴴ = (1 : Sq V) ⊗ₖ (1 - binFlagProj S) := by
    unfold K
    rw [conjTranspose_kronecker, conjTranspose_one, hp, ← mul_kronecker_mul,
      Matrix.one_mul, hi]
    ext i j : 1
    rw [← one_kronecker_one (m := V) (n := W)]
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  rw [he]
  exact PosSemidef.one.kronecker (binFlagProj_effect S).2

theorem winCommute_bound (ha : IsQuantumState A) (hr : IsQuantumState R)
    (hc : (c • D - R).PosSemidef)
    (he : c • (binFlagProj S * D * (binFlagProj S)ᴴ) = R)
    (T : CPTPMap (U × W) (V × W)) (ht : T.apply (A ⊗ₖ D) = B ⊗ₖ D) :
    let K := (1 : Sq V) ⊗ₖ binFlagProj S
    (B - (binChannel_drop V W).apply (K * T.apply (A ⊗ₖ R) * Kᴴ)).PosSemidef := by
  intro K
  have hx : A ⊗ₖ (c • D - R) = c • (A ⊗ₖ D) - A ⊗ₖ R := by
    rw [← kronecker_smul]
    ext i j : 1
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  have h := T.apply_posSemidef (ha.1.kronecker hc)
  rw [hx, CPTPMap.apply_sub, CPTPMap.apply_smul, ht] at h
  have hp := (binChannel_drop V W).apply_posSemidef (h.mul_mul_conjTranspose_same K)
  have hk : K * (c • (B ⊗ₖ D)) * Kᴴ = B ⊗ₖ R := by
    unfold K
    rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← kronecker_smul, he]
  rwa [Matrix.mul_sub, Matrix.sub_mul, hk, CPTPMap.apply_sub, binChannel_drop_tensor,
    hr.2, one_smul] at hp

theorem winCommute_fill {G : Type} [Fintype G] [DecidableEq G] (U : CPTPMap G V)
    {K X Y : Sq G} (hb : IsQuantumState B) (hx : X.trace = 1)
    (hk : (1 - K * Kᴴ).PosSemidef) (hy : K * Y * Kᴴ = Y)
    (hd : (B - U.apply (K * X * Kᴴ)).PosSemidef) :
    ∃ T : CPTPMap G V, T.apply X = B ∧ T.apply Y = U.apply Y := by
  obtain ⟨Z,hz,he⟩ := binChannel_normalize hb hd
  obtain ⟨T,ht⟩ := binChannel_post_fill U hk hz
  refine ⟨T, ?_, ?_⟩
  · rw [trace_sub, hb.2, U.apply_trace] at he
    rw [ht, hx, he, add_sub_cancel]
  · rw [ht, hy, sub_self, zero_smul, add_zero]

end QuantumCommon
