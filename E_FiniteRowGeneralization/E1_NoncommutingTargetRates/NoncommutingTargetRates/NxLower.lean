import NxLowerMap

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q I A B O : Type} [Fintype D] [Fintype U] [Fintype Q] 
    [DecidableEq D] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq O]

local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R

theorem lower_frame (m : ℕ) (f : PathFrame D U Q) {P : Sq D}
    (he : f.vᴴ * P * f.v = FloorP U Q) :
    FrameMat m Unit f.v * ManySpace m Unit (FloorP U Q) * (FrameMat m Unit f.v)ᴴ =
      ManySpace m Unit P := by
  have hp : f.v * FloorP U Q * f.vᴴ = P := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,f.row,Matrix.one_mul,
      Matrix.mul_assoc,f.row,Matrix.mul_one]
  have hh : FloorTensor (fun _ : Fin m => FloorP U Q) (1:Sq Unit) =
      ManySpace m Unit (FloorP U Q) := floor_tensor_const _ _ _
  rw [← hh,frame_conj]
  simp only [hp]
  exact floor_tensor_const P (1:Sq Unit) m

theorem path_up_lower (f : PathFrame D U Q) (W : CPTPMap V H)
    (C : Super m (U ⊕ Q) R Unit) {P : Sq D} {γ : ℝ}
    (he : f.vᴴ * P * f.v = FloorP U Q) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hl : (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R γ)) ≤
      choiOnPairs (ActionMap C)) :
    ((1/2:ℝ)*(γ / Fintype.card U)^m) • ((1:Sq E) ⊗ₖ ManySpace m Unit P) ≤
      choiOnPairs (ActionMap (PathUp f W C)) := by
  obtain ⟨J,hJ⟩ := iso_channel (FrameMat m Unit f.v)ᴴ
    (by rw [conjTranspose_conjTranspose,frame_rows m Unit f.v f.row])
  have hh := lower_pre (W.comp J) (ActionMap C) (reset_half_lower _ hg hg' hl)
  rw [← lower_frame m f he]
  apply lower_post _ _ _ hh
  intro X
  rw [path_up_apply,LinearMap.comp_apply]
  change _ = FrameMat m Unit f.v * ActionMap C ((W.comp J).apply X) * _
  rw [CPTPMap.comp_apply,hJ,conjTranspose_conjTranspose]

end NoncommutingTargetRates
