import QuantumCommon.WinMomentSupport
import QuantumCommon.WinFace

/-! One exponent works for every choice of the support frames on all powers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem winMoment_face (hx : (X 0).PosSemidef) :
    ∃ L : ℕ, ∀ (n : ℕ) (u : WinFace (fun i => tensorPowerMat (X i) n)),
      ∀ i, (u.weakPos.1.eigenvalues i)⁻¹ ≤ ((2:ℝ)^L)^n := by
  obtain ⟨L,hL⟩ := winMoment_support_width hx
  exact ⟨L,fun n u => hL n u.H u.U (u.fixed 0) u.weakPos⟩

theorem winMoment_faces (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef) :
    ∃ L M : ℕ, ∀ (n m : ℕ) (u : WinFace (fun i => tensorPowerMat (X i) n))
      (v : WinFace (fun i => tensorPowerMat (Y i) m)),
      (∀ i, (u.weakPos.1.eigenvalues i)⁻¹ ≤ (2:ℝ)^max (L*n) (M*m)) ∧
      (∀ j, (v.weakPos.1.eigenvalues j)⁻¹ ≤ (2:ℝ)^max (L*n) (M*m)) := by
  obtain ⟨L,hL⟩ := winMoment_face (X := X) hx
  obtain ⟨M,hM⟩ := winMoment_face (X := Y) hy
  exact ⟨L,M,fun n m u v =>
    ⟨fun i => winMoment_block_le (hL n u i) (le_max_left _ _),
      fun j => winMoment_block_le (hM m v j) (le_max_right _ _)⟩⟩

end QuantumCommon
