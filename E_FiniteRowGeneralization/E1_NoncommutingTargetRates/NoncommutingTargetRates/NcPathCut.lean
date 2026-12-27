import NcPathCorner

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory Real QCert QuantumCommon

variable {m l g h : ℕ} {D I O R U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {M B H E : ℝ}
local notation "W" => Fin m → U ⊕ Q
local notation "JReg" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "Emb" => BMat (manyIn Q : Space m U Unit → V)
local notation "HIn" => Space m U JReg

theorem path_decoder_apply (f : PathFrame D U Q) (A : Sq HIn) :
    (ActionMap (PathDecoder m l f) (ManyInset Q A)).submatrix
      (fun w => (w,())) (fun w => (w,())) = (DecodeChannel Q m l f.u).apply A := by
  let Φ := WideDecode Q m l f.u
  have hu : Φ.apply (ManyInset Q A) = (DecodeChannel Q m l f.u).apply A :=
    wide_decode_restrict f.u A
  change (ActionMap (SuperMat m (U ⊕ Q) JReg Unit (TapeUnit Φ).toLinearMap)
    (ManyInset Q A)).submatrix _ _ = _
  rw [action_recover,← hu]
  ext x y
  exact tape_unit_apply Φ _ x y

def PathAligned (f : PathFrame D U Q) (A : Super m D Unit Unit)
    (F : CPTPMap W V) : Prop :=
  ∀ X : Sq V, (FrameMat m Unit f.v)ᴴ *
    ActionMap A (FrameMat m Unit f.v * X * (FrameMat m Unit f.v)ᴴ) * FrameMat m Unit f.v =
    F.apply (X.submatrix (fun w => (w,())) (fun w => (w,())))

theorem path_down_apply (f : PathFrame D U Q) (l : ℕ) (A : Super m D Unit Unit)
    (F : CPTPMap W V) (hf : PathAligned f A F) (X : Sq (Space m U (Register m l Q))) :
    ActionMap (PathDown l f A) X = (LocalSlice l f.u F).apply X := by
  have hh := path_action_corner (ExtendSlots (RebaseSlot f.v) A * PathDecoder m l f) X
  refine hh.trans ?_
  rw [path_action_mul,LinearMap.comp_apply,frame_rebase,hf,path_decoder_apply]
  change Embᴴ * F.apply ((DecodeChannel Q m l f.u).apply X) * Emb =
    (SliceCP Emb (F.comp (DecodeChannel Q m l f.u))).apply X
  rw [slice_apply,CPTPMap.comp_apply]

theorem path_down_grid (f : PathFrame D U Q) (l : ℕ) (A : Super m D Unit Unit)
    (F : CPTPMap W V) (hf : PathAligned f A F) :
    PathDown l f A = DecodeGrid l f.u F := by
  have he : ActionMap (PathDown l f A) = (LocalSlice l f.u F).toLinearMap :=
    LinearMap.ext (path_down_apply f l A F hf)
  exact (action_grid _).symm.trans (congrArg (fun T => SuperMat m U (Register m l Q) Unit T) he)

end NoncommutingTargetRates
