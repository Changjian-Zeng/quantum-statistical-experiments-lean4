import OrbitControl
import PulseMemory
import Abelian

/-! The joint channel comparison only needs strict positivity of the rows. The same observation applies to the commutator test. -/

noncomputable section
namespace OrbitFlags
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory LieMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2500000

variable {d h : ℕ} {X : Fin h → Space d}
  {a : Fin h} {ρ : Space d} {e : ℕ} {S : Coordinates (2*e) → ℂ → Space d}

theorem block_pulse_supply (hf : ∀ i, (X i).PosDef) (hρ : IsFaithfulState ρ)
    (hS : TracePulseSystem X a e S) (μ : Measure (Coordinates (2*e))) (n m : ℕ) :
    TraceStripSupply X ρ e S μ n m := by
  obtain ⟨P,j,y,D,L,v,hs,cv,_,out,dj,⟨t,ht,hv⟩,rfl⟩ := hS
  intro b _ A ha ω hω Φ _ le
  obtain ⟨Q,cu,hr⟩ := pulse_joint P j D out dj ht cv hv hs (fun i => (hf i)) ha Φ le
  let B := fun x => L (1,v x)
  let F := anchorField (anchor (X a)) B
  let U := anchorField (anchor (A a)) Q
  have cs : Continuous (boundaryMotion F).uncurry := pulse_joint_continuous P j D cv hs
  have us : ∀ x (s : ℝ), F x (Complex.I*s) ∈ unitaryGroup (Fin d) ℂ :=
    anchor_unitary (cfc_predicate Real.log _) B
  have uu : ∀ x (s : ℝ), U x (Complex.I*s) ∈ unitaryGroup (Fin b) ℂ :=
    anchor_unitary (cfc_predicate Real.log _) Q
  refine ⟨{
    F := axisMotion Φ hρ hω cs cu us uu
    W := axisInput n F U ρ ω
    source := rfl
    factor := Eventually.of_forall (axisInput_trace n hρ hω us uu)
    cont := Eventually.of_forall (axis_boundary_continuous Φ hρ hω cs cu us uu)
    U := U
    auxiliary := anchor_normalized _ Q
    contract := ?_
    compare := ?_
    V := (boundaryMotion U).uncurry
    Y := fun z => phaseField (jointState m ρ ω) (-(Complex.I*z.1))
    unit := axis_unit uu
    fix := fun z => axis_fix m hρ hω z.1
    product := fun _ => rfl
  }⟩
  · exact fun T hT => Eventually.of_forall fun x => pulse_contract Φ B Q hρ hω x (hr x) T hT
  · exact Eventually.of_forall fun x => pulse_compare Φ B Q hρ hω x (hr x)

theorem block_exponent_zero_iff (hf : ∀ i, (X i).PosDef) (a : Fin h) :
    exponent X a = 0 ↔ ∀ i j, Commute (X i) (X j) := by
  refine ⟨fun he => ?_, fun e => commuting_exponent e a⟩
  have hp := exact_exponent X a
  rw [he, mul_zero] at hp
  let G := hull (generators X a)
  have ab : ∀ P ∈ G, ∀ Q ∈ G, Commute P Q := (peak_zero_iff _).mp hp
  let U := cfc (fun x : ℝ => x ^ (-(1:ℝ)/2)) (X a)
  let Y (i : Fin h) := U * X i * U
  have hU : IsStrictlyPositive U := by
    rw [show U = CFC.rpow (X a) (-(1:ℝ)/2) from
      (CFC.rpow_eq_cfc_real (hf a).isStrictlyPositive.nonneg).symm]
    exact IsStrictlyPositive.rpow _ _ (hf a).isStrictlyPositive
  have hY (i : Fin h) : IsStrictlyPositive (Y i) := by
    have e := (hf i).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU.isUnit)
    rw [show Uᴴ = U from hU.isSelfAdjoint] at e
    exact e.isStrictlyPositive
  have hA : CFC.log (X a) ∈ G := hull_includes (generators X a) (Set.mem_insert _ _)
  have hB (i : Fin h) : CFC.log (Y i) ∈ G :=
    hull_includes (generators X a) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have right (i j) : Commute (Y i) (Y j) := by
    have e := (ab _ (hB i) _ (hB j)).exp_left.exp_right
    rwa [CFC.exp_log _ (hY i),CFC.exp_log _ (hY j)] at e
  have left (i) : Commute U (Y i) := by
    have e := (ab _ hA _ (hB i)).exp_left.exp_right
    rw [CFC.exp_log _ (hf a).isStrictlyPositive,CFC.exp_log _ (hY i)] at e
    exact e.cfc_real _
  have mid (i j) : Commute (X i) (Y j) := remove_outer hU.isUnit (left j) (right i j)
  have ux (i) : Commute U (X i) :=
    (remove_outer hU.isUnit (Commute.refl U) (left i).symm).symm
  exact fun i j => remove_outer hU.isUnit (ux j) (mid j i).symm

end OrbitFlags

#print axioms OrbitFlags.block_pulse_supply
#print axioms OrbitFlags.block_exponent_zero_iff
