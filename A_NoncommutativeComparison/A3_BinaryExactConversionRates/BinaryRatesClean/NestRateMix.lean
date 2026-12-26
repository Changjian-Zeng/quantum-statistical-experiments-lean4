import NestStrictMonoid
import NestStrictSupport
import NestEqualTransfer
import NestCompactSingle

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

open NestCompact

omit [Fintype G] [DecidableEq G] in
theorem recover_rows (Y : Fin 2 → Sq G) : binaryRows (Y 0) (Y 1) = Y := by
  funext i
  fin_cases i <;> rfl

theorem mix_move (h : Exact X Y) (d : D) :
    Exact (mixedTarget (X 0) (X 1) d.val) (mixedTarget (Y 0) (Y 1) d.val) :=
  NestEqual.mix_exact (by rw [recover_rows,recover_rows]; exact h) d.val

def smooth (x : M) (d : D) : M :=
  Quotient.lift (s:=equivalence) (fun a : Rows =>
    pack (mixed_state (a.state 0) (a.state 1) d.property))
    (fun _ _ h => antisymm ((mix_move h.1 d))
      ((mix_move h.2 d))) x

theorem smooth_pack (hx : ∀ i, IsQuantumState (X i)) (d : D) :
    smooth (pack hx) d = pack (mixed_state (hx 0) (hx 1) d.property) := rfl

theorem smooth_step (x : M) (d e : D) (h : d ≤ e) : R (smooth x d) (smooth x e) := by
  obtain ⟨a,rfl⟩ := place_surj x
  exact (mixed_step a.state _ _ h)

theorem smooth_mono {x y : M} (h : R x y) (d : D) : R (smooth x d) (smooth y d) := by
  obtain ⟨a,rfl⟩ := place_surj x
  obtain ⟨b,rfl⟩ := place_surj y
  exact (mix_move (place_exact.mp h) d)

theorem smooth_drop (x : M) (d : D) : R x (smooth x d) := by
  obtain ⟨a,rfl⟩ := place_surj x
  exact (source_mix a.state d.property)

end NestTensor
#print axioms NestTensor.recover_rows
#print axioms NestTensor.mix_move
#print axioms NestTensor.smooth
#print axioms NestTensor.smooth_pack
#print axioms NestTensor.smooth_step
#print axioms NestTensor.smooth_mono
#print axioms NestTensor.smooth_drop
