import QuantumCommon.WinJoint
import QuantumCommon.MeanFrameSupport
import QuantumCommon.MeanBlockTest

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I : Type} [Fintype I] [DecidableEq I] {X : Fin 2 → Sq I}

/-- Two nested orthonormal frames, specified without any conversion map. -/
structure WinFace (X : Fin 2 → Sq I) where
  H : Type
  W : Type
  [fh : Fintype H]
  [fw : Fintype W]
  [dh : DecidableEq H]
  [dw : DecidableEq W]
  [nh : Nonempty H]
  [nw : Nonempty W]
  U : Matrix I H ℂ
  J : Matrix H W ℂ
  hu : Uᴴ * U = 1
  hj : Jᴴ * J = 1
  fixed : ∀ i, U * Uᴴ * X i = X i
  anchor : J * Jᴴ * (Uᴴ * X 1 * U) = Uᴴ * X 1 * U
  weakPos : (Uᴴ * X 0 * U).PosDef
  corePos : (Jᴴ * (Uᴴ * X 1 * U) * J).PosDef

attribute [instance] WinFace.fh WinFace.fw WinFace.dh WinFace.dw WinFace.nh WinFace.nw

def WinFace.weak (u : WinFace X) := u.Uᴴ * X 0 * u.U
def WinFace.core (u : WinFace X) := u.Jᴴ * (u.Uᴴ * X 1 * u.U) * u.J

theorem winFace_exists (hx : ∀ i, IsQuantumState (X i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin) :
    Nonempty (WinFace X) := by
  have hne : X 0 ≠ 0 := fun h => by have e := (hx 0).2; rw [h,trace_zero] at e; exact zero_ne_one e
  obtain ⟨H,f,d,n,U,hu,h₀,hp⟩ := frame_support_single (hx 0).1 hne
  have h₁ : U * Uᴴ * X 1 = X 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨v,hv⟩ := hs (show X 1 *ᵥ Pi.single i 1 ∈ LinearMap.range (X 1).mulVecLin from ⟨_,rfl⟩)
    change X 0 *ᵥ v = X 1 *ᵥ Pi.single i 1 at hv
    rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec, h₀]
  have htr : (Uᴴ * X 1 * U).trace = 1 := (mean_compress_trace U h₁).trans (hx 1).2
  have hn : Uᴴ * X 1 * U ≠ 0 := by
    intro h; rw [h,trace_zero] at htr; exact zero_ne_one htr
  obtain ⟨W,g,e,m,J,hj,hz,hr⟩ := frame_support_single ((hx 1).1.conjTranspose_mul_mul_same U) hn
  refine ⟨⟨H,W,U,J,hu,hj,?_,hz,hp,hr⟩⟩
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

theorem winFace_full (u : WinFace X) (hx : ∀ i, IsQuantumState (X i)) :
    State u.weak ∧ State u.core ∧
    Exact X ![u.weak,u.J * u.core * u.Jᴴ] ∧
    Exact ![u.weak,u.J * u.core * u.Jᴴ] X := by
  have h := mean_isometry_exact u.U (fun i => (hx i).1) u.hu u.fixed
  have hz := ((hx 1).1.conjTranspose_mul_mul_same u.U).1
  have he : (fun i => u.Uᴴ * X i * u.U) = ![u.weak,u.J * u.core * u.Jᴴ] := by
    funext i
    fin_cases i
    · rfl
    · have e := congrArg Matrix.conjTranspose u.anchor
      rw [conjTranspose_mul,hz.eq,conjTranspose_mul,conjTranspose_conjTranspose] at e
      change u.Uᴴ * X 1 * u.U = u.J * (u.Jᴴ * (u.Uᴴ * X 1 * u.U) * u.J) * u.Jᴴ
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u.anchor,Matrix.mul_assoc _ u.J u.Jᴴ,e]
  rw [he] at h
  exact ⟨⟨u.weakPos,(mean_compress_trace u.U (u.fixed 0)).trans (hx 0).2⟩,
    ⟨u.corePos,(mean_compress_trace u.J u.anchor).trans
      ((mean_compress_trace u.U (u.fixed 1)).trans (hx 1).2)⟩,h⟩

end QuantumCommon
