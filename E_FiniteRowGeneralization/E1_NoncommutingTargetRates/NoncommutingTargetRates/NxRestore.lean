import NxUpGood
import NxGroup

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


local notation "S" => Super m D Unit Unit
local notation "L" => Fin m → U ⊕ Q
variable {G J : Type} [Fintype G] [DecidableEq G] [Fintype J] {P : Matrix G G ℝ}

scoped notation "WordBack" => (fun {m : ℕ} {D U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (f : PathFrame D U Q) (X : Sq (Fin m → D)) =>
    (FrameWord m (PathFrame.v f))ᴴ * X * FrameWord m (PathFrame.v f))
scoped notation "SpaceSend" => (fun {m : ℕ} {D U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    (f : PathFrame D U Q) (X : Sq (Space m (U ⊕ Q) Unit)) =>
    FrameMat m Unit (PathFrame.v f) * X * (FrameMat m Unit (PathFrame.v f))ᴴ)

theorem aligned_restore (f : PathFrame D U Q) (A : S) (F : CPTPMap L V)
    (ha : PathAligned f A F) (X : Sq (Fin m → D)) :
    SpaceSend f (F.apply (WordBack f X)) = ActionMap A (X ⊗ₖ (1:Sq Unit)) := by
  have hh := ha ((WordBack f X) ⊗ₖ (1:Sq Unit))
  have he (Z : Sq L) :
      (Z ⊗ₖ (1:Sq Unit)).submatrix (fun w => (w,())) (fun w => (w,())) = Z := by
    ext
    simp
  rw [he,← frame_pull_word,← Matrix.mul_assoc,← Matrix.mul_assoc,frame_rows m Unit _ f.row,
    Matrix.one_mul,Matrix.mul_assoc (X ⊗ₖ (1:Sq Unit)),frame_rows m Unit _ f.row,Matrix.mul_one] at hh
  rw [← hh]
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_rows m Unit _ f.row,Matrix.one_mul,
    Matrix.mul_assoc,frame_rows m Unit _ f.row,Matrix.mul_one]

theorem word_back_state (f : PathFrame D U Q) {X : Sq (Fin m → D)} (hx : IsQuantumState X) :
    IsQuantumState (WordBack f X) := by
  have hr : FrameWord m f.v * (FrameWord m f.v)ᴴ = 1 := by
    rw [word_frame_star,word_frame_mul,f.row]
    exact tensorPowerMat_one m
  exact ⟨hx.1.conjTranspose_mul_mul_same _,by rw [trace_mul_cycle,hr,Matrix.one_mul,hx.2]⟩

end NoncommutingTargetRates
