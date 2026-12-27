import NxBalance

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {m l g h : ℕ} {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Preorder T] [Fintype T] [DecidableEq T]
    {P : T → Sq D} {γ : T → ℝ} {a ε s : ℝ} {b : T} {p : T → (Unit ⊕ T) → ℝ}

local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R
local notation "S" => Super m D Unit Unit
local notation "L" => Fin m → U ⊕ Q
local notation "W" => CPTPMap V H

structure ChainRow (P : T → Sq D) (γ : T → ℝ) (l : ℕ) (i : T) (A : S) : Prop where
  physical : QCert.channel (ActionMap A)
  upper : ∀ j, i ≤ j → goodAt l (P j) A
  reserve : ∃ (k : T) (d : ℕ), 0 < d ∧ d ≤ Fintype.card D ∧
    ((1/2:ℝ) * (γ k / d)^m) • ((1:Sq E) ⊗ₖ ManySpace m Unit (P i)) ≤
      choiOnPairs (ActionMap A)

def ChainGoal (P : T → Sq D) (γ : T → ℝ) (Ω : T → Sq (Fin m → D)) (i : T) (A : S) : Prop :=
  ∃ (k : T) (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
    (f : PathFrame D U Q), f.vᴴ * P i * f.v = FloorP U Q ∧
    ActionMap A (Ω i ⊗ₖ (1:Sq Unit)) =
      SpaceSend f (NoisePower m Q f.u (γ k) (WordBack f (Ω i) ⊗ₖ (1:Sq Unit)))

def encoderFor (P : T → Sq D) (i : T) (g : ℕ) (f : PathFrame D U Q) (Y : W) : Prop :=
  f.vᴴ * P i * f.v = FloorP U Q ∧ KrausDegree g Y.toCPMap ∧ keepsCode f.u Y ∧
    ∀ j, i ≤ j → fills (f.vᴴ * P j * f.v) Y

omit [DecidableEq T] [Fintype T] in
theorem frame_feed {r : T} (f : PathFrame D U Q) (he : f.vᴴ * P r * f.v = FloorP U Q)
    (B : T → S) (hb : ∀ i, QCert.channel (ActionMap (B i))) (hs : ∀ i, goodAt l (P i) (B i))
    (low : GroupBelow r → S) (hl : ∀ j, ChainRow P γ l j.val (low j))
    (hp : ∀ i j, i ≤ j → j ≤ i → P i = P j)
    (i : GroupRows r) (j : GroupRest r) :
    ∃ F : CPTPMap L V, PathAligned f (GroupTail r B low i j) F ∧ sparseSafe l F := by
  have hh : QCert.channel (ActionMap (GroupTail r B low i j)) ∧
      goodAt l (P r) (GroupTail r B low i j) := by
    rcases j with _ | j
    · rw [← hp i.val r i.property.1 i.property.2]
      exact ⟨hb _,hs _⟩
    exact ⟨(hl j).physical,(hl j).upper _ j.property.le⟩
  obtain ⟨F,hF⟩ := path_frame_aligned f _ hh.1
  exact ⟨F,hF,path_frame_safe f he hh.2 hF⟩

end NoncommutingTargetRates
