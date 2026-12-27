import NxSafe
import NxRare

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q J I : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype I]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq I]


local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R
local notation "W" => CPTPMap V H


theorem path_up_apply (f : PathFrame D U Q) (J : W) (C : Super m (U ⊕ Q) R Unit) (X : Sq E) :
    ActionMap (PathUp f J C) X = FrameMat m Unit f.v *
      ActionMap C (J.apply ((FrameMat m Unit f.v)ᴴ * X * FrameMat m Unit f.v)) *
      (FrameMat m Unit f.v)ᴴ := by
  rw [frame_rebase,← frame_star,conjTranspose_conjTranspose,path_action_mul,LinearMap.comp_apply,
    action_recover]
  rfl

theorem path_up_channel (f : PathFrame D U Q) (J : W) (C : Super m (U ⊕ Q) R Unit)
    (hc : QCert.channel (ActionMap C)) : QCert.channel (ActionMap (PathUp f J C)) := by
  apply frame_unitary_channel f.vᴴ f.rev (by rw [conjTranspose_conjTranspose,f.col])
  rw [path_action_mul,action_recover]
  obtain ⟨L,hL⟩ := (channel_iff_kraus _).mp hc
  refine (channel_iff_kraus _).mpr ⟨L.comp J,fun X => ?_⟩
  rw [CPTPMap.comp_apply,hL]
  rfl

theorem frame_pull_word (f : PathFrame D U Q) (X : Sq (Fin m → D)) :
    (FrameMat m Unit f.v)ᴴ * (X ⊗ₖ (1 : Sq Unit)) * FrameMat m Unit f.v =
      ((FrameWord m f.v)ᴴ * X * FrameWord m f.v) ⊗ₖ (1:Sq Unit) := by
  rw [frame_word,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    conjTranspose_one,Matrix.one_mul,Matrix.one_mul]

theorem frame_pull_rare (f : PathFrame D U Q) (P : Sq D) {X : Sq (Fin m → D)}
    (hx : LinearMap.range X.mulVecLin ≤ rareSpace P m l) :
    LinearMap.range ((FrameWord m f.v)ᴴ * X * FrameWord m f.v).mulVecLin ≤
      rareSpace (f.vᴴ * P * f.v) m l := by
  have h := frame_rare (B := f.vᴴ * P * f.v) («V» := f.vᴴ)
    (by rw [Matrix.mul_assoc _ f.v,f.row,Matrix.mul_one]) hx
  rwa [← word_frame_star,conjTranspose_conjTranspose] at h

end NoncommutingTargetRates
