import NxFrameLocal

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q J I : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype I]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq I]


local notation "W" => Fin m → U ⊕ Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "B" => BMat (manyIn Q : Space m U Unit → V)

def goodAt (l : ℕ) (P : Sq D) (A : Super m D Unit Unit) : Prop :=
  ∀ X : Sq (Fin m → D), LinearMap.range X.mulVecLin ≤ rareSpace P m l →
    ManySpace m Unit P * ActionMap A (X ⊗ₖ (1 : Sq Unit)) =
      ActionMap A (X ⊗ₖ (1 : Sq Unit))

omit [Fintype D] [DecidableEq D] in
theorem unit_attach (X : Sq E) :
    X.submatrix (fun w => (w,())) (fun w => (w,())) ⊗ₖ (1:Sq Unit) = X := by
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  simp

theorem path_frame_aligned (f : PathFrame D U Q) (A : Super m D Unit Unit)
    (ha : QCert.channel (ActionMap A)) : ∃ F : CPTPMap W V, PathAligned f A F := by
  obtain ⟨G,hG⟩ := (channel_iff_kraus _).mp (frame_unitary_channel f.v f.col f.row A ha)
  let Z := BMat (fun w : W => (w,()))
  obtain ⟨J,hJ⟩ := iso_channel Z (bmat_gram (by exact fun _ _ e => congrArg Prod.fst e))
  have he (X : Sq V) :
      Z * X.submatrix (fun w => (w,())) (fun w => (w,())) * Zᴴ = X := by
    ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
    simp [Z,Matrix.mul_apply,ite_mul,mul_ite]
  refine ⟨G.comp J,fun X => ?_⟩
  rw [CPTPMap.comp_apply,hG,hJ,he,frame_rebase]

omit [DecidableEq D] [DecidableEq U] in
theorem frame_push (m : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (Z : Matrix D U ℂ) (P : Sq U) (A : Sq D) (h : Z * P = A * Z) :
    FrameMat m I Z * ManySpace m I P = ManySpace m I A * FrameMat m I Z := by
  have hp := floor_tensor_const P (1:Sq I) m
  have ha := floor_tensor_const A (1:Sq I) m
  change BoxMat (fun _ : Fin m => P) (1:Sq I) = ManySpace m I P at hp
  change BoxMat (fun _ : Fin m => A) (1:Sq I) = ManySpace m I A at ha
  rw [← hp,← ha,box_mul,box_mul]
  simp only [h]

theorem path_frame_safe (f : PathFrame D U Q) {P : Sq D} (he : f.vᴴ * P * f.v = FloorP U Q)
    {A : Super m D Unit Unit} {F : CPTPMap W V} (ha : goodAt l P A) (hf : PathAligned f A F) :
    sparseSafe l F := by
  intro X hx
  have h : f.v * FloorP U Q = P * f.v := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,f.row,Matrix.one_mul]
  have h' : f.vᴴ * P = FloorP U Q * f.vᴴ := by
    rw [← he,Matrix.mul_assoc,f.row,Matrix.mul_one]
  have hz := ha _ (frame_rare h (frame_sparse hx))
  have hw := hf (X ⊗ₖ (1:Sq Unit))
  have hx' : (X ⊗ₖ (1:Sq Unit)).submatrix (fun w => (w,())) (fun w => (w,())) = X := by
    ext
    simp
  have hu : FrameMat m Unit f.v * (X ⊗ₖ (1:Sq Unit)) * (FrameMat m Unit f.v)ᴴ =
      (FrameWord m f.v * X * (FrameWord m f.v)ᴴ) ⊗ₖ (1:Sq Unit) := by
    rw [frame_word,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      conjTranspose_one,Matrix.one_mul,Matrix.one_mul]
  rw [hx',hu] at hw
  rw [← hw,frame_image,← Matrix.mul_assoc,← Matrix.mul_assoc,frame_star,
    ← frame_push m Unit f.vᴴ P _ h',Matrix.mul_assoc _ (ManySpace m Unit P),hz]

end NoncommutingTargetRates
