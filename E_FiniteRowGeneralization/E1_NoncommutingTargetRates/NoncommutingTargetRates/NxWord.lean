import NxAdapt
import NxFrameChannel
import NxRareSpace
import NcPath

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q J I : Type} [Fintype D] [Fintype U] [Fintype Q] [Fintype I]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] [DecidableEq I]


scoped notation "FrameWord" => (fun {D U : Type} (m : ℕ) (A : Matrix D U ℂ) =>
  Matrix.of fun (x : Fin m → D) (y : Fin m → U) => ∏ j, A (x j) (y j))

omit [Fintype D] [Fintype Q] [DecidableEq D] [DecidableEq U] [DecidableEq Q] in
theorem word_frame_mul (m : ℕ) (V : Matrix D U ℂ) (B : Matrix U Q ℂ) :
    FrameWord m V * FrameWord m B = FrameWord m (V * B) := by
  ext x y
  simp only [Matrix.mul_apply,of_apply,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype D] [Fintype U] [DecidableEq D] [DecidableEq U] in
theorem word_frame_star (m : ℕ) (V : Matrix D U ℂ) :
    (FrameWord m V)ᴴ = FrameWord m Vᴴ := by
  ext
  simp [conjTranspose_apply]

omit [Fintype D] [Fintype U] [DecidableEq D] [DecidableEq U] in
theorem frame_word (m : ℕ) (I : Type) [DecidableEq I] (V : Matrix D U ℂ) :
    FrameMat m I V = FrameWord m V ⊗ₖ (1:Sq I) := by
  ext x y
  simp only [of_apply,kroneckerMap_apply,mul_comm]

omit [DecidableEq D] [DecidableEq U] in
theorem frame_pass_slot (V : Matrix D U ℂ) (A : Fin m → Sq U) (B : Fin m → Sq D)
    (h : ∀ j, V * A j = B j * V) :
    FrameWord m V * SlotTensor A = SlotTensor B * FrameWord m V := by
  ext x y
  have he := congrArg (fun C : Fin m → Matrix D U ℂ => ∏ j, C j (x j) (y j))
    (funext h : (fun j => V * A j) = fun j => B j * V)
  simp only [Matrix.mul_apply,of_apply]
  simpa only [Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib] using he

end NoncommutingTargetRates
