import LpiCompatible
import LpiProject

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]
def GridBounds (P : Finset T → Sq D) (K : ℕ) (A : ℝ) : Prop :=
  1 ≤ K ∧ 1 ≤ A ∧
  (∀ s t, 1 + Mass (Scale 1) (Letter (P s-P t)) ≤ A) ∧
  (∀ s n (f : Pol), f.IsHomogeneous n →
    Mass (Scale 1) (Sand (P s-P ∅) (P s-P ∅) f) ≤ A^n * Mass (Scale 1) f) ∧
  ∀ (S : Finset (Finset T)) (n l : ℕ) (p : Finset T → Pol) (M : ℝ), 0 ≤ M →
    (∀ i ∈ S, (p i).IsHomogeneous n) → (∀ i ∈ S, Mass (Scale 1) (p i) ≤ M) →
    (∀ i ∈ S, ∀ j ∈ S, p i - p j ∈ (DefectIdeal (P i) ⊔ DefectIdeal (P j))^(K*l)) →
    ∃ q : Pol, q.IsHomogeneous n ∧ Mass (Scale 1) q ≤ A^(n+l+1)*M ∧
      ∀ i ∈ S, q - p i ∈ (DefectIdeal (P i))^l

omit [DecidableEq T] in
theorem grid_bounds (P : Finset T → Sq D) : ∃ K A, GridBounds P K A := by
  obtain ⟨K,hK,C,hC,gl⟩ := glue_uniform univ (fun s => DefectForm (P s))
    (fun _ _ => letter_hom _)
  choose a ha hm using fun s => sand_gain (P s-P ∅)
  obtain ⟨B,hB⟩ := (Set.finite_range a).bddAbove
  let w (r : Finset T × Finset T) := 1 + Mass (Scale 1) (Letter (P r.1-P r.2))
  obtain ⟨W,hW⟩ := (Set.finite_range w).bddAbove
  let A := max C (max B W)
  have hca : C ≤ A := le_max_left _ _
  refine ⟨K,A,by omega,hC.trans hca,?_,?_,?_⟩
  · intro s t
    exact (hW (Set.mem_range_self (s,t))).trans ((le_max_right B W).trans (le_max_right C _))
  · intro s n f hf
    have e : a s ≤ A := (hB (Set.mem_range_self s)).trans ((le_max_left B W).trans (le_max_right C _))
    exact (hm s n f hf).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (ha s)) e _) (mass_nonneg (scale_nn zero_le_one) _))
  intro S n l p M hM hh he hi
  obtain ⟨q,hq,hb,hu⟩ := gl S (subset_univ S) n l p M hM hh he hi
  exact ⟨q,hq,hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hC) hca _) hM),hu⟩


end LocalPolynomialInterpolation
