import SbPower
import SbWeight

namespace CatSep
open QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder

private theorem normalize_rest {I : Type} [Fintype I] {Y V D : Sq I}
    (hy : IsQuantumState Y) (hv : IsQuantumState V) (hd : IsQuantumState D)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : (1-p)^2 • V + p^2 • D ≤ Y) :
    ∃ H : Sq I, IsQuantumState H ∧ Y = (1-p)^2 • V + p^2 • D + (2*p*(1-p)) • H := by
  let A := Y - ((1-p)^2 • V + p^2 • D)
  have hA : A.PosSemidef := Matrix.le_iff.mp h
  have hc : 0 < 2*p*(1-p) := mul_pos (by positivity) (sub_pos.mpr hp')
  have htr : A.trace = (2*p*(1-p)) • (1:ℂ) := by
    dsimp only [A]
    rw [trace_sub, trace_add, trace_smul, trace_smul, hy.2, hv.2, hd.2, ← add_smul,
      show 2*p*(1-p) = 1 - ((1-p)^2 + p^2) by ring, sub_smul, one_smul]
  refine ⟨(2*p*(1-p))⁻¹ • A, ⟨hA.smul (inv_nonneg.mpr hc.le), ?_⟩, ?_⟩
  · rw [trace_smul, htr, inv_smul_smul₀ hc.ne']
  · rw [smul_inv_smul₀ hc.ne', show A = Y - ((1-p)^2 • V + p^2 • D) from rfl,
      add_sub_cancel]

private theorem residual_of_length {k n : ℕ} (hk : 2 ≤ k) (hn : n+2 = 2*k) :
    ∃ D : Sq (Fin (n+2) → Fin 2), IsQuantumState D ∧
      ∀ (s : Bool) (j : ℝ), (j=1 ∨ j=2) →
        ∃ H : Sq (Fin (n+2) → Fin 2), IsQuantumState H ∧
          tensorPowerMat (mix s (j * t k)) (n+2) =
            (1-j*w k)^2 • tensorPowerMat center (n+2) + (j*w k)^2 • D +
              (2*(j*w k)*(1-j*w k)) • H := by
  have hv := tensorPowerMat_isQuantumState center_state (n+2)
  have hd := altWord_state center_state n
  refine ⟨altWord n, hd, ?_⟩
  intro s j hj
  obtain ⟨ht, ht', hw, hw'⟩ := row_parameters hk hj
  have hy := tensorPowerMat_isQuantumState (mix_state s ht.le ht'.le) (n+2)
  refine normalize_rest hy hv hd hw hw' ?_
  have hc := center_weight hk hj
  rw [← hn] at hc
  have ha := alt_weight hk hj (show n+1 ≤ 2*k by omega)
  exact le_trans (add_le_add (smul_le_smul_of_nonneg_right hc hv.1.nonneg)
    (smul_le_smul_of_nonneg_right ha hd.1.nonneg))
    (word_lower center_state s (side_state s) ht.le ht'.le n)

theorem residual {k : ℕ} (hk : 2 ≤ k) :
    ∃ D : Sq (Fin (2*k) → Fin 2), IsQuantumState D ∧
      ∀ (s : Bool) (j : ℝ), (j=1 ∨ j=2) →
        ∃ H : Sq (Fin (2*k) → Fin 2), IsQuantumState H ∧
          tensorPowerMat (mix s (j * t k)) (2*k) =
            (1-j*w k)^2 • tensorPowerMat center (2*k) + (j*w k)^2 • D +
              (2*(j*w k)*(1-j*w k)) • H := by
  have hn : 2*k-2+2 = 2*k := by omega
  have h := residual_of_length hk hn
  rwa [hn] at h

end CatSep
