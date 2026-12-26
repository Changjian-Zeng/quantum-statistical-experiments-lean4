import MeasurementScore
import QuantumFlags.MeasureChannel

noncomputable section
namespace MeasuredRadius
open Matrix Real BlockDiagMemory QuantumFlags
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℂ}

theorem diagonal_root {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    CFC.sqrt (labelState p) = labelState (fun i => sqrt (p i)) := by
  have nonneg (w : I → ℝ) (h : ∀ i, 0 ≤ w i) : 0 ≤ labelState w :=
    (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (h i)).nonneg
  apply (CFC.sqrt_eq_iff _ _ (nonneg p hp) (nonneg _ fun _ => sqrt_nonneg _)).mpr
  rw [labelState,diagonal_mul_diagonal,labelState]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← sq,sq_sqrt (hp i)]

theorem diagonal_fidelity {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    rootFidelity (labelState p) (labelState q) = ∑ j, sqrt (p j*q j) := by
  have e : labelState (fun j => sqrt (p j)) * labelState q *
      labelState (fun j => sqrt (p j)) = labelState (fun j => p j*q j) := by
    simp only [labelState,diagonal_mul_diagonal]
    congr 1
    funext j
    rw [mul_right_comm,← Complex.ofReal_mul,← sq,sq_sqrt (hp j),Complex.ofReal_mul]
  rw [rootFidelity,diagonal_root hp,e,diagonal_root (fun j => mul_nonneg (hp j) (hq j)),
    labelState,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]

theorem measured_fidelity (M : Test I) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    rootFidelity P Q ≤ ∑ j, sqrt (M.read P j * M.read Q j) := by
  classical
  have meas (X : Matrix I I ℂ) (hx : X.PosSemidef) :
      ∑ j, (X * M.effect j).trace • labelPoint j = labelState (M.read X) := by
    simp_rw [fun j => (M.real hx j).1]
    exact point_mixture _
  obtain ⟨J,hJ,A,tp,e,f⟩ := measure_prepare M.effect labelPoint M.positive M.complete
    point_positive point_trace P Q _ _ (meas P hp) (meas Q hq)
  let F := (Fintype.equivFin J).symm
  let Φ : CPTPMap I M.Event := {
    krausLen := Fintype.card J
    kraus := A ∘ F
    trace_preserving := (Equiv.sum_comp F (fun j => (A j)ᴴ * A j)).trans tp }
  have u : Φ.apply P = labelState (M.read P) :=
    (Equiv.sum_comp F (fun j => A j * P * (A j)ᴴ)).trans e
  have v : Φ.apply Q = labelState (M.read Q) :=
    (Equiv.sum_comp F (fun j => A j * Q * (A j)ᴴ)).trans f
  refine (rootFidelity_cptp_mono Φ hp hq).trans_eq ?_
  rw [u,v,diagonal_fidelity (fun j => (M.real hp j).2) (fun j => (M.real hq j).2)]

end MeasuredRadius

#print axioms MeasuredRadius.diagonal_root
#print axioms MeasuredRadius.diagonal_fidelity
#print axioms MeasuredRadius.measured_fidelity
