import NxRestore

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

theorem global_balance (f : PathFrame D U Q) (γ : ℝ) (JY : W) (hy : keepsCode f.u JY)
    (hinv : IsUnit P.det) (p : G → J → ℝ) (A : G → J → S) (F : G → J → CPTPMap L V)
    (hf : ∀ i j, sparseSafe l (F i j)) (ha : ∀ i j, PathAligned f (A i j) (F i j))
    (i : G) {Ω : Sq (Fin m → D)} (ho : IsQuantumState Ω)
    (hr : LinearMap.range (WordBack f Ω).mulVecLin ≤ rareSpace (FloorP U Q) m l) :
    let M := fun v j => DecodeGrid l f.u (F v j)
    (∑ t, (P i t : ℂ) • ActionMap (PathUp f JY (FloorMix Q f.u γ (P⁻¹ t) p M))
        (Ω ⊗ₖ (1:Sq Unit))) +
        ∑ j, (p i j : ℂ) • ActionMap (A i j) (Ω ⊗ₖ (1:Sq Unit)) =
          SpaceSend f (NoisePower m Q f.u γ (WordBack f Ω ⊗ₖ (1:Sq Unit))) := by
  obtain ⟨X,_,hX,_,he⟩ := rare_balance f.u γ hinv p F hf i (word_back_state f ho) hr
  have hw : JY.apply ((WordBack f Ω) ⊗ₖ (1:Sq Unit)) = RareCode f.u X := by
    simpa only [hX] using hy X
  intro M
  rw [← he]
  change _ = FrameMat m Unit f.v * (_ + _) * (FrameMat m Unit f.v)ᴴ
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [path_up_apply,frame_pull_word,Matrix.mul_smul,Matrix.smul_mul]
    rw [hw]
  · rw [Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg ((p i j : ℂ) • ·) (aligned_restore f _ _ (ha i j) Ω).symm

end NoncommutingTargetRates
