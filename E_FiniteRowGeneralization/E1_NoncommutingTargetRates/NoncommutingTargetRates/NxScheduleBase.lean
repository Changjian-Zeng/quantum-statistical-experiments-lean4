import NxChain
import NxChainExact
import NxZero
import NxLimit
import NxReturn
import SupportCompletion

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n b b₀ c h l g t N : ℕ} {r η C κ β ρ ε e d a s L : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Preorder T] {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D}
    {u : T} {γ : T → ℝ} {p : T → (Unit ⊕ T) → ℝ}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit

scoped notation "ScheduleProj" => (fun {T D : Type} [Fintype D] (Y : T → Sq D) (i : T) =>
  Ortho (LinearMap.range (Matrix.mulVecLin (Y i))))

def EncodersAt (P : T → Sq D) (m l g : ℕ) : Prop :=
  ∀ r, ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
    (f : PathFrame D U Q) (Y : CPTPMap (Space m (U ⊕ Q) Unit)
      (Space m (U ⊕ Q) (Register m l Q))), encoderFor P r g f Y

def CanEncode (P : T → Sq D) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ δ*m →
    ∃ g : ℕ, (g:ℝ) ≤ ρ*m ∧ EncodersAt P m l g

theorem EncodersAt.mono (he : EncodersAt P m l g) (ht : g ≤ t) :
    EncodersAt P m l t := by
  intro i
  obtain ⟨U,Q,_,_,_,_,f,F,hp,hg,hk,hh⟩ := he i
  refine ⟨U,Q,_,_,_,_,f,F,hp,?_,hk,hh⟩
  rw [degree_side] at hg ⊢
  exact fun k j v => zero_degree_mono ht (hg k j v)

omit [DecidableEq D] in
theorem schedule_equal (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (i j : T) (h : i ≤ j) (h' : j ≤ i) : ScheduleProj Y i = ScheduleProj Y j :=
  congrArg (fun S : Submodule ℂ (D → ℂ) => Ortho S)
    (le_antisymm ((ho i j).mp h) ((ho j i).mp h'))

omit [DecidableEq D] in
theorem schedule_sub (ho : ∀ i j, i ≤ j ↔
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (i j : T) (h : i ≤ j) : ScheduleProj Y j * ScheduleProj Y i = ScheduleProj Y i := by
  obtain ⟨_,_,hr⟩ := ortho_spec (LinearMap.range (Y i).mulVecLin)
  obtain ⟨_,hp,hs⟩ := ortho_spec (LinearMap.range (Y j).mulVecLin)
  exact projection_mul_of_le hp (hr.le.trans (((ho i j).mp h).trans hs.ge))

end NoncommutingTargetRates
