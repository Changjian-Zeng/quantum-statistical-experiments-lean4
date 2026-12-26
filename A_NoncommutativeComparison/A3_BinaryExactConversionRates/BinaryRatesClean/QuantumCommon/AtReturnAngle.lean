import QuantumCommon.AtAngleOrder
import QuantumCommon.AtReturnTag

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000

variable {I J : Type} [Fintype I]

def atReturnAngle (E Q : J → Sq I) (σ : J → ℝ) : Fin 2 → J → Sq I :=
  ![E,fun g => (atAngleU (E g) (Q g) (σ g))ᴴ]

/-- Recovery at a spectral angle uses the full trace and the adjoint on row one. -/
theorem atReturn_angle (Y : Fin 2 → Sq I) (P Q E : J → Sq I) (σ : J → ℝ)
    (l : Fin 2 → J → ℝ)
    (hy : ∀ i, IsQuantumState (Y i)) (hc : ∀ g, AtAngle (P g) (Q g) (E g) (σ g))
    (hl : ∀ i g, 0 ≤ l i g)
    (h₀ : ∀ g, (l 0 g:ℂ) • P g ≤ Y 0) (h₁ : ∀ g, (l 1 g:ℂ) • Q g ≤ Y 1) :
    AtReturnData Y (atReturnAngle E Q σ) (fun g => (E g).trace.re) σ l := by
  refine ⟨hy,fun g => (hc g).trace_pos,fun g => ⟨(hc g).pos.le,(hc g).le_one⟩,
    hl,?_,fun g => (hc g).returnData.2.2.2.2,?_⟩
  · intro i g
    fin_cases i
    · exact (hc g).returnData.2.2.1
    · exact (hc g).returnData.2.2.2.1
  · intro i g
    have mono {A B : Sq I} (h : A ≤ B) : (l i g:ℂ) • A ≤ (l i g:ℂ) • B := by
      apply sub_nonneg.mp
      rw [← smul_sub]
      exact ((sub_nonneg.mpr h).posSemidef.smul
        (show (0:ℂ) ≤ (l i g:ℂ) by exact_mod_cast hl i g)).nonneg
    fin_cases i
    · change (l 0 g:ℂ) • (E g * (E g)ᴴ) ≤ Y 0
      rw [(hc g).returnData.1]
      exact (mono (hc g).Ele).trans (h₀ g)
    · change (l 1 g:ℂ) • ((atAngleU (E g) (Q g) (σ g))ᴴ *
        ((atAngleU (E g) (Q g) (σ g))ᴴ)ᴴ) ≤ Y 1
      rw [(hc g).returnData.2.1]
      exact (mono (hc g).Fle).trans (h₁ g)

end QuantumCommon
