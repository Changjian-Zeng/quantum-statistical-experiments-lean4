import QuantumDivergenceIdentification.States
import PhaseProduct
import VariationalArcs
import ReadSum
import PinRevEqualPower
import ArcLinks

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open CircleRead JointGrid PeakForms CongruentForms RegularBridge WindowBridge
variable {L : Type} [Fintype L]

open TargetForms
set_option maxHeartbeats 1600000

structure Factor (A : ∀ X : Packet L, Sq X.D) : Prop where
  pos : ∀ X, (A X).PosDef
  sum : ∀ X Y, A (X.sum Y) = fromBlocks (A X) 0 0 (A Y)
  mul : ∀ X Y, A (X.prod Y) = A X ⊗ₖ A Y

theorem single_factor (j : PhaseLabel L) : Factor (directRead j) := by
  have e : directRead j = readOp (reflect j) := funext (direct_eq j)
  rw [e]
  exact ⟨read_pos _,read_sum _,read_product _⟩

def padded (j : PhaseLabel (Option L)) (X : Packet L) : Sq X.D :=
  directRead j (withIdentity X)

theorem padded_factor (j : PhaseLabel (Option L)) : Factor (padded j) := by
  refine ⟨fun X => (single_factor j).pos (withIdentity X),?_,?_⟩
  · intro X Y
    apply Eq.trans _ ((single_factor j).sum (withIdentity X) (withIdentity Y))
    unfold padded
    rw [direct_eq,direct_eq]
    refine read_reindex (reflect j) (withIdentity (X.sum Y)) ((withIdentity X).sum (withIdentity Y)) (Equiv.refl (X.D ⊕ Y.D)) ?_
    intro i
    cases i with
    | some i => rfl
    | none =>
      change (1 : Sq (X.D ⊕ Y.D)) = fromBlocks 1 0 0 1
      ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  · intro X Y
    apply Eq.trans _ ((single_factor j).mul (withIdentity X) (withIdentity Y))
    unfold padded
    rw [direct_eq,direct_eq]
    refine read_reindex (reflect j) (withIdentity (X.prod Y)) ((withIdentity X).prod (withIdentity Y)) (Equiv.refl (X.D × Y.D)) ?_
    intro i
    cases i with
    | some i => rfl
    | none => exact (Matrix.one_kronecker_one).symm

omit [Fintype L] in
theorem combine_factor {A B : ∀ X : Packet L, Sq X.D} (a : Factor A) (b : Factor B) :
    Factor (coupled A B) := by
  refine ⟨fun X => coupled_pos (a.pos _) (b.pos _),?_,?_⟩
  · intro X Y
    have e : B (X.sum Y) = blk (B X) (B Y) := b.sum X Y
    have f : A (X.sum Y) = blk (A X) (A Y) := a.sum X Y
    unfold coupled
    rw [e,f]
    change CFC.sqrt (blk (B X) (B Y)) * blk (A X) (A Y) * CFC.sqrt (blk (B X) (B Y)) =
      blk (CFC.sqrt (B X) * A X * CFC.sqrt (B X)) (CFC.sqrt (B Y) * A Y * CFC.sqrt (B Y))
    rw [form_sqrt_sum (b.pos X) (b.pos Y),blk_mul,blk_mul]
  · intro X Y
    unfold coupled
    rw [a.mul,b.mul]
    change CFC.sqrt (B X ⊗ₖ B Y) * (A X ⊗ₖ A Y) * CFC.sqrt (B X ⊗ₖ B Y) = _
    rw [form_sqrt_prod (b.pos X) (b.pos Y),← mul_kronecker_mul,← mul_kronecker_mul]

theorem double_factor (j k : PhaseLabel (Option L)) : Factor (directPair j k) :=
  combine_factor (padded_factor (reflect j)) (padded_factor k)

omit [Fintype L] in
theorem trace_laws {A : ∀ X : Packet L, Sq X.D} (a : Factor A) {q : ℝ} (hq : 0 < q)
    (X Y : Packet L) :
    traceValue A q (X.sum Y) = traceValue A q X + traceValue A q Y ∧
    traceValue A q (X.prod Y) = traceValue A q X * traceValue A q Y := by
  refine ⟨trace_add hq a.pos a.sum X Y,?_⟩
  have pos : (massPower (A X) q).PosDef := by
    simpa using (PinRev.mass_angle (a.pos X) (-q)).2
  have im := (Complex.nonneg_iff.mp pos.posSemidef.trace_nonneg).2
  unfold traceValue
  rw [a.mul]
  change (massPower (A X ⊗ₖ A Y) q).trace.re = _
  rw [PinRev.mass_product (a.pos X) (a.pos Y),trace_kronecker,Complex.mul_re,← im,zero_mul,sub_zero]

end QuantumDivergenceIdentification
