import ReadMatrix
import ReadInverse

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CongruentForms ExteriorPowers SphereCalculus SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem inverse_scalar {D : Type} [Fintype D] [DecidableEq D] (A : Sq D)
    {t : ℝ} (ht : 0 < t) (x : D → ℂ) :
    inverseForm (t • A) x = t⁻¹ * inverseForm A x := by
  simpa only [neg_neg, Real.exp_neg, Real.exp_log ht] using
    inverse_exp_neg A (-Real.log t) x

variable {L : Type} [Fintype L]

omit [Fintype L] in
theorem energy_scalar (k : PhaseLabel L) (X : Packet L) {t : ℝ} (ht : 0 < t)
    (P : X.D → Polynomial ℂ) :
    labelEnergy (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht))
      0 k.pick P = t⁻¹ * labelEnergy X 0 k.pick P := by
  unfold labelEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change Real.exp 0 * inverseForm (t • X.val (k.pick w)) (vecAt P (w ())) =
    t⁻¹ * (Real.exp 0 * inverseForm (X.val (k.pick w)) (vecAt P (w ())))
  rw [inverse_scalar _ ht, Real.exp_zero, one_mul, one_mul]

theorem read_scale (k : PhaseLabel L) (X : Packet L) {t : ℝ} (ht : 0 < t) :
    readOp k (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) =
      t • readOp k X := by
  let Y := packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)
  refine inverse_unique (D := X.D) (read_pos k Y) ((read_pos k X).smul ht) ?_
  intro x
  refine (read_value k Y x).trans (Eq.trans ?_
    ((inverse_scalar (readOp k X) ht x).trans (congrArg (t⁻¹ * ·) (read_value k X x))).symm)
  have eq : {a | ∃ P, vecAt P 0 = x ∧ labelEnergy Y 0 k.pick P = a} =
      (fun r => t⁻¹ * r) '' {a | ∃ P, vecAt P 0 = x ∧ labelEnergy X 0 k.pick P = a} := by
    ext a
    constructor
    · rintro ⟨P, p, rfl⟩
      exact ⟨_, ⟨P, p, rfl⟩, (energy_scalar k X ht P).symm⟩
    · rintro ⟨_, ⟨P, p, rfl⟩, rfl⟩
      exact ⟨P, p, energy_scalar k X ht P⟩
  apply (low_glb k Y x).unique
  exact (congrArg (fun s => IsGLB s (t⁻¹ * low k X x)) eq).mpr
    (IsGLB.mul_left (inv_pos.mpr ht).le (low_glb k X x))

end CircleRead

#print axioms CircleRead.inverse_scalar
#print axioms CircleRead.energy_scalar
#print axioms CircleRead.read_scale
