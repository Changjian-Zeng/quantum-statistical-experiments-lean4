import QuantumCommon.AltHellyEigen
import QuantumCommon.AltCheck

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

/-- A single anchored matrix realizes a uniform spectral threshold on a rational grid. -/
def AltGridShift (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ)
    (t : ℝ) (C : Sq (u.W × v.W)) : Prop :=
  C ∈ altDomain u v ∧ ∀ z ∈ T, (altMatrix u v c z C - t • (1 : Sq u.W)).PosSemidef

theorem altGridShift_zero (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ)
    (C : Sq (u.W × v.W)) :
    AltGridShift u v c T 0 C ↔ WinSDP u v c T C := by
  simp only [AltGridShift, zero_smul, sub_zero]
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨h.1,h.2.1,h.2.2.1,hz⟩
  · intro h
    exact ⟨⟨h.1,h.2.1,h.2.2.1,by simp⟩,h.2.2.2⟩

theorem altGridShift_choi (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ)
    (t : ℝ) (Ψ : CPTPMap u.W v.W) :
    AltGridShift u v c T t (choiOnPairs Ψ.toLinearMap) ↔
      Ψ.apply u.core = v.core ∧ ∀ z ∈ T,
        (altMatrix u v c z (choiOnPairs Ψ.toLinearMap) - t • (1 : Sq u.W)).PosSemidef := by
  constructor
  · rintro ⟨h,hz⟩
    have he := h.2.2.1
    rw [linearOfChoi_of_choi] at he
    exact ⟨he,hz⟩
  · rintro ⟨h,hz⟩
    exact ⟨winSDP_iff.mpr ⟨Ψ,rfl,h,by simp⟩,hz⟩

theorem altGridShift_channels (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) (t : ℝ) :
    (∃ C, AltGridShift u v c T t C) ↔
      ∃ Ψ : CPTPMap u.W v.W, AltGridShift u v c T t (choiOnPairs Ψ.toLinearMap) := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨Ψ,he,_,_⟩ := winSDP_iff.mp (show WinSDP u v 1 ∅ C from h.1)
    exact ⟨Ψ,he.symm ▸ h⟩
  · exact fun ⟨_,h⟩ => ⟨_,h⟩

theorem altGridShift_fails (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (c : ℝ) (T : Finset ℚ) {r : ℝ}
    (h : ∀ t, (∃ C, AltGridShift u v c T t C) ↔ t ≤ r) :
    AltFails u v c T ↔ r < 0 := by
  rw [altFails_iff hx hy u v c T, ← not_le, ← h 0, not_exists]
  simp only [altGridShift_zero]

end QuantumCommon
