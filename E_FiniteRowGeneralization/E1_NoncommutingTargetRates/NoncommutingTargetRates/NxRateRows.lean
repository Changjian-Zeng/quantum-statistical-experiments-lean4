import NxRateBase
import NxInd

namespace NoncommutingTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open CentralTargetRates DirectionalCalibration SymmetricCondition
open scoped ENNReal Kronecker
variable {T I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J} {τ : Sq I} {σ : Sq J}

variable [Nonempty J]

theorem rate_injective [Fintype T] [DecidableEq T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective X) (hσ : IsFaithfulState σ) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y := by
  let _ : Preorder T := Preorder.lift (fun i => LinearMap.range (Y i).mulVecLin)
  have ho (i j : T) : i ≤ j ↔ LinearMap.range (Y i).mulVecLin ≤
      LinearMap.range (Y j).mulVecLin := Iff.rfl
  exact rate_schedule hx hy hi hσ ho

theorem noncommuting_rate_eq_free [Fintype T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hσ : IsFaithfulState σ) :
    asymptoticRateOf (plainBlocks X Y) = freeRate X Y := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => exact (rate_empty hx hy).1.trans (rate_empty hx hy).2.symm
  | inr h =>
    refine le_antisymm (ordinary_le_free X hy) ?_
    by_cases hf : 0 < freeRate X Y
    case neg => exact (le_of_not_gt hf).trans bot_le
    let U : Type := ↥(Set.range X)
    let f : U → T := fun u => Classical.choose u.property
    have hrep (u : U) : X (f u) = u.val := Classical.choose_spec u.property
    let g : T → U := Set.rangeFactorization X
    let _ : Nonempty U := (Set.range_nonempty X).to_subtype
    let _ : Fintype U := Fintype.ofFinite U
    have hi : Function.Injective (X ∘ f) := by
      intro u v he
      exact Subtype.ext ((hrep u).symm.trans (he.trans (hrep v)))
    have hx' : ∀ i, IsQuantumState ((X ∘ f) i) := fun i => hx (f i)
    have hy' : ∀ i, IsQuantumState ((Y ∘ f) i) := fun i => hy (f i)
    have hr := rate_injective hx' hy' hi hσ
    refine (free_restrict hx Y f).trans (hr.ge.trans ?_)
    have eqX : (X ∘ f) ∘ g = X := funext fun i => hrep (g i)
    have eqY : (Y ∘ f) ∘ g = Y := funext fun i =>
      DirectionalCalibration.positive_equal hx hf (f (g i)) i (hrep (g i))
    have hr' := rate_restrict hx' hy' g
    rwa [eqX,eqY] at hr'

end NoncommutingTargetRates
