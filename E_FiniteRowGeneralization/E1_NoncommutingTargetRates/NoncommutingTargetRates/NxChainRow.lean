import NxChainDefs
import NxLower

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

variable {r : T} {Ω : T → Sq (Fin m → D)}
open scoped Matrix.Norms.Operator


omit [Fintype T] [DecidableEq T] in
theorem chain_row {i : GroupRows r} (he : ∀ j k, j ≤ k → k ≤ j → P j = P k)
    (hh : ∀ j k, j ≤ k → P k * P j = P j)
    (f : PathFrame D U Q) (Y : W) (hy : encoderFor P r g f Y)
    (hg : 0 ≤ γ r) (hg' : γ r ≤ 1)
    (C : Super m (U ⊕ Q) R Unit) (hc : QCert.channel (ActionMap C))
    (hl : (1/2:ℝ) • choiOnPairs (ActionMap (FloorSuper m U Q R (γ r))) ≤
      choiOnPairs (ActionMap C))
    (hs : ∀ Z : Sq (U ⊕ Q), Z*Z = Z → Z * FloorP U Q = FloorP U Q →
      ∀ X, ManySpace m R Z * X = X → ManySpace m Unit Z * ActionMap C X = ActionMap C X) :
    ChainRow P γ l i.val (PathUp f Y C) := by
  refine ⟨path_up_channel f Y C hc,?_,?_⟩
  · intro j hij
    have hrj := i.property.2.trans hij
    obtain ⟨ha,hb⟩ := frame_covers f (P r) (P j) hy.1 (hh j j le_rfl) (hh r j hrj)
    exact path_up_good f _ Y (hy.2.2.2 _ hrj) C (hs _ ha hb)
  let _ : Nonempty U := ⟨f.u⟩
  refine ⟨r,Fintype.card U,Fintype.card_pos,?_,?_⟩
  · rw [← f.card,Fintype.card_sum]
    exact Nat.le_add_right _ _
  rw [he i.val r i.property.1 i.property.2]
  exact path_up_lower f Y C hy.1 hg hg' hl

end NoncommutingTargetRates
