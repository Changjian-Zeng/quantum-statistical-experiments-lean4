import QuantumCommon.WinGrid
import QuantumCommon.WinFaceTest

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


def WinReads (u : WinFace X) (v : WinFace Y) (Ψ : CPTPMap u.W v.W) (c s : ℝ) : Prop :=
  (s⁻¹ • (u.columnᴴ * mpow (X 0) (-s) * u.column -
    (c^(-s)) • meanDualApply Ψ (v.columnᴴ * mpow (Y 0) (-s) * v.column))).PosSemidef

theorem winFace_grid {r : ℝ} (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) (hr : 1 < r) :
    ∃ T : Finset ℚ, (∀ q ∈ T, WinLabel q) ∧
      ∀ Ψ : CPTPMap u.W v.W, Ψ.apply u.core = v.core →
        (∀ q ∈ T, WinReads u v Ψ c (q:ℝ)) → WinMeets u v Ψ (c*r*r) := by
  obtain ⟨T,hT,h⟩ := winGrid u.weakPos.eigenvalues_pos v.weakPos.eigenvalues_pos
    (by linarith : 0 < c) hr
  refine ⟨T,hT,fun Ψ hΨ hq => ⟨hΨ,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hr.le) hr.le,?_⟩⟩
  obtain ⟨V,hv,_,hF⟩ := winPsi Ψ v.hj v.weakPos
  specialize h u.W (binEffects ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
    (winSpecQ v.weakPos V) (binEffects_psd _) (winSpecQ_psd v.weakPos V)
    ((winGram u.weakPos u.hj).trans (winSpecQ_sum v.weakPos hv).symm)
  have he (s : ℝ) (a : ℝ) : WinSample
      (binEffects ((u.weakPos.1.eigenvectorUnitary : Sq u.H)ᴴ * u.J))
      (winSpecQ v.weakPos V) u.weakPos.1.eigenvalues v.weakPos.1.eigenvalues a s ↔
      WinReads u v Ψ a s := by
    unfold WinSample WinReads
    rw [hF,← winFace_read u hx s,← winFace_read v hy s]
    rfl
  intro s hl hu hn
  apply (he s _).mp
  exact h (fun q hq' => (he _ _).mpr (hq q hq')) s hl hu hn

end QuantumCommon
