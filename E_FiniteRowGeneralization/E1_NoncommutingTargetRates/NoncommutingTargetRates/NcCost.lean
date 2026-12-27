import NcCostProduct
import NcCostSuper

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]

variable [Fintype D] [Fintype I] [Fintype O] {M N : ℝ}

theorem nu_test {C : ℝ} (hC : 0 ≤ C) (p : Super m D I O → ℝ)
    (h0 : p 0 ≤ 0)
    (ha : ∀ A B, p (A+B) ≤ p A + p B)
    (hs : ∀ (z : ℂ) A, p (z • A) ≤ ‖z‖ * p A)
    (ht : ∀ a : Atom m D I O, p (AtomMat a) ≤ C * AtomWeight M a)
    (A : Super m D I O) : p A ≤ C * Nu M A := by
  apply le_mul_nu hC
  rintro s ⟨ι,_,c,a,h,rfl⟩
  rw [← h,Finset.mul_sum]
  have hh (t : Finset ι) :
      p (∑ i ∈ t, c i • AtomMat (a i)) ≤ ∑ i ∈ t, C * (‖c i‖ * AtomWeight M (a i)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | @insert i t hi ih =>
      rw [sum_insert hi,sum_insert hi]
      refine (ha _ _).trans (add_le_add ?_ ih)
      exact (hs _ _).trans ((mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _)).trans
        (le_of_eq (mul_left_comm _ _ _)))
  exact hh _

theorem nu_map_le {D' I' O' : Type} [Fintype D'] [Fintype I'] [Fintype O']
    [DecidableEq D'] [DecidableEq I'] [DecidableEq O'] {n : ℕ}
    (h : 1 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (f : Super m D I O →ₗ[ℂ] Super n D' I' O')
    (ht : ∀ a : Atom m D I O, Nu M (f (AtomMat a)) ≤ C * AtomWeight N a)
    (A : Super m D I O) : Nu M (f A) ≤ C * Nu N A := by
  apply nu_test hC (fun X => Nu M (f X)) _ _ _ ht
  · rw [map_zero,nu_zero h]
  · intro X Y
    rw [map_add]
    exact nu_add_le h _ _
  · intro z X
    rw [map_smul]
    exact nu_smul_le h _ _

theorem nu_norm_le {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    {C : ℝ} (hC : 0 ≤ C) (f : Super m D I O →ₗ[ℂ] V)
    (ht : ∀ a : Atom m D I O, ‖f (AtomMat a)‖ ≤ C * AtomWeight M a)
    (A : Super m D I O) : ‖f A‖ ≤ C * Nu M A := by
  apply nu_test hC (fun X => ‖f X‖) _ _ _ ht
  · simp
  · intro X Y
    rw [map_add]
    exact norm_add_le _ _
  · intro z X
    rw [map_smul,norm_smul]

end NoncommutingTargetRates
