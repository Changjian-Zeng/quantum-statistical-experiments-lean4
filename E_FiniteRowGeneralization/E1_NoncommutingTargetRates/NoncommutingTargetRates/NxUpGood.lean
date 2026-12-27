import NxUp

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


def fills (P : Sq (U ⊕ Q)) (J : W) : Prop :=
  ∀ X : Sq (Fin m → U ⊕ Q), LinearMap.range X.mulVecLin ≤ rareSpace P m l →
    ManySpace m R P * J.apply (X ⊗ₖ (1:Sq Unit)) = J.apply (X ⊗ₖ (1:Sq Unit))

def keepsCode (u : U) (J : W) : Prop :=
  ∀ X : Sq (Sparse m l U Q),
    let B := BMat (Subtype.val : Sparse m l U Q → (Fin m → U ⊕ Q))
    J.apply ((B * X * Bᴴ) ⊗ₖ (1:Sq Unit)) = RareCode u X

theorem path_up_good (f : PathFrame D U Q) (P : Sq D)
    (J : W) (hf : fills (f.vᴴ * P * f.v) J) (C : Super m (U ⊕ Q) R Unit)
    (hc : ∀ Z, ManySpace m R (f.vᴴ * P * f.v) * Z = Z →
      ManySpace m Unit (f.vᴴ * P * f.v) * ActionMap C Z = ActionMap C Z) :
    goodAt l P (PathUp f J C) := by
  intro X hx
  have hw := hc _ (hf _ (frame_pull_rare f P hx))
  have hp : f.v * (f.vᴴ * P * f.v) = P * f.v := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.row,Matrix.one_mul]
  rw [path_up_apply,frame_pull_word,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← frame_push m Unit f.v _ P hp,Matrix.mul_assoc _ (ManySpace m Unit (f.vᴴ * P * f.v)),hw]

theorem frame_covers (f : PathFrame D U Q) (A P : Sq D) (he : f.vᴴ * A * f.v = FloorP U Q)
    (hp : P * P = P) (ha : P * A = A) :
    (f.vᴴ * P * f.v) * (f.vᴴ * P * f.v) = f.vᴴ * P * f.v ∧
    (f.vᴴ * P * f.v) * FloorP U Q = FloorP U Q := by
  rw [← he]
  constructor <;> rw [Matrix.mul_assoc,← Matrix.mul_assoc f.v,← Matrix.mul_assoc f.v,
    f.row,Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc P]
  · rw [hp,Matrix.mul_assoc]
  · rw [ha,Matrix.mul_assoc]

end NoncommutingTargetRates
