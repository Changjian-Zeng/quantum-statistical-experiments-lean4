import ReadMatrix
import ReadInverse
import PureEnergy

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CongruentForms ExteriorPowers SphereCalculus SphereMoments MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]

theorem inverse_antitone {A B : Sq D} (a : A.PosDef) (b : B.PosDef)
    (h : A ≤ B) (x : D → ℂ) : inverseForm B x ≤ inverseForm A x := by
  obtain ⟨y, eq⟩ := inverse_tangent b x
  have r := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at r
  exact eq.trans_le ((sub_le_sub_left (sub_nonneg.mp r) _).trans (energy_tangent a x y))

theorem read_mono (k : PhaseLabel L) {A B : L → Sq D}
    (a : ∀ i, (A i).PosDef) (b : ∀ i, (B i).PosDef) (h : ∀ i, A i ≤ B i) :
    readOp k (packetOf A a) ≤ readOp k (packetOf B b) := by
  let X := packetOf A a
  let Y := packetOf B b
  refine inverse_order (D := D) (read_pos k X) (read_pos k Y) ?_
  intro x
  apply (base_read k X x).2
  rintro _ ⟨P, hp, rfl⟩
  refine ((base_read k Y x).1 ⟨P, hp, rfl⟩).trans ?_
  apply integral_mono (label_int Y 0 k.pick k.meas P) (label_int X 0 k.pick k.meas P)
  intro w
  change Real.exp 0 * inverseForm (B (k.pick w)) (vecAt P (w ())) ≤
    Real.exp 0 * inverseForm (A (k.pick w)) (vecAt P (w ()))
  exact mul_le_mul_of_nonneg_left (inverse_antitone (a _) (b _) (h _) _) (Real.exp_pos _).le

theorem read_pull (k : PhaseLabel L) (W : Packet L) {J : Type} [Fintype J]
    (i : PhaseLabel J) (f : J → L) (e : ∀ w, f (i.pick w) = k.pick w) :
    readOp i (packetOf (fun j => W.val (f j)) (fun j => W.hp (f j))) = readOp k W := by
  let X := packetOf (fun j => W.val (f j)) (fun j => W.hp (f j))
  have energy (P : W.D → Polynomial ℂ) : labelEnergy X 0 i.pick P = labelEnergy W 0 k.pick P := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change Real.exp 0 * inverseForm (W.val (f (i.pick w))) (vecAt P (w ())) =
      Real.exp 0 * inverseForm (W.val (k.pick w)) (vecAt P (w ()))
    rw [e]
  refine inverse_unique (D := W.D) (read_pos i X) (read_pos k W) ?_
  intro x
  apply le_antisymm
  · apply (base_read k W x).2
    rintro _ ⟨P, hp, rfl⟩
    exact (base_read i X x).1 ⟨P, hp, energy P⟩
  · apply (base_read i X x).2
    rintro _ ⟨P, hp, rfl⟩
    exact (base_read k W x).1 ⟨P, hp, (energy P).symm⟩

end CircleRead

#print axioms CircleRead.inverse_antitone
#print axioms CircleRead.read_mono
#print axioms CircleRead.read_pull
