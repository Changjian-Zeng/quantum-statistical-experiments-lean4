import RayEquivalence
import DirectionBox

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid SingleSign CongruentForms PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {L : Type} [Fintype L] {I : Type*} {c : L → ℝ}
    {N M : I → ∀ W : Packet L, Sq W.D}

theorem upper_interval (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (u : ∀ i, UpperLaw c (N i)) (W : Packet L) [Nonempty W.D] :
    ∃ b : ℝ, 0 < b ∧ ∀ i, N i W ≤ b • (1 : Sq W.D) := by
  obtain ⟨l, K, pl, pk, bounds⟩ := direction_interval W.hp
  obtain ⟨p, one⟩ := degree_parts hn hd
  refine ⟨K*l, mul_pos pk pl, fun i => ((u i).le W).trans ?_⟩
  calc
    _ ≤ ∑ j, degreePart c j • ((K*l) • (1 : Sq W.D)) :=
      Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left (bounds j).2 (p j)
    _ = _ := by rw [← Finset.sum_smul, one, one_smul]

theorem peak_interval (hn : ∀ i, 0 ≤ c i) (hd : 0 < ∑ i, c i)
    (m : ∀ i, Compatible (M i)) (u : ∀ i, UpperLaw c (N i))
    (cj : ∀ i X, N i (conjInput X) = (M i X).map star)
    (iv : ∀ i X, N i (invInput X) = (M i X)⁻¹) (X : Packet L) [Nonempty X.D] :
    ∃ K : ℝ, ∀ i, topValue (M i) 1 X • (M i X)⁻¹ ≤ K • (1 : Sq X.D) := by
  have : Nonempty (conjInput X).D := inferInstanceAs (Nonempty X.D)
  have : Nonempty (invInput X).D := inferInstanceAs (Nonempty X.D)
  obtain ⟨a, _, ca⟩ := upper_interval hn hd u (conjInput X)
  obtain ⟨b, pb, ib⟩ := upper_interval hn hd u (invInput X)
  refine ⟨a*b, fun i => ?_⟩
  have ci := ca i
  have ii := ib i
  rw [cj] at ci
  rw [iv] at ii
  have ma : M i X ≤ a • (1 : Sq X.D) := by
    change ((M i X)ᴴ)ᵀ ≤ a • (1 : Sq X.D) at ci
    rw [((m i).pos X).1.eq] at ci
    have t := (Matrix.le_iff.mp ci).transpose
    rw [transpose_sub, transpose_smul, transpose_one, transpose_transpose] at t
    exact Matrix.le_iff.mpr t
  have ta : topValue (M i) 1 X ≤ a := by
    rw [top_eigen X ((m i).pos X), Real.rpow_one]
    exact peak_le (density_eigen ((m i).pos X) ma)
  have pt := ((compatible_top (m i)).pos X ‹Nonempty X.D›).le
  refine (smul_le_smul_of_nonneg_left ii pt).trans ?_
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right ta pb.le)
    Matrix.PosSemidef.one.nonneg

end CircleLimits

#print axioms CircleLimits.upper_interval
#print axioms CircleLimits.peak_interval
