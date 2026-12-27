import LpiSandSymbol
import LpiLift

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates
open SupportCompletion NonorthogonalBalancing
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

omit [DecidableEq D] [Fintype D] in
theorem bridge_tens (Q : Sq D) : SlotSymm (Tens n Q) := by
  intro x y e
  exact Equiv.prod_comp e (fun j => Q (x j) (y j))

omit [DecidableEq D] in
theorem bridge_mul {A B : Sq (Fin n → D)} (ha : SlotSymm A) (hb : SlotSymm B) :
    SlotSymm (A*B) := by
  intro x y e
  let T := e.symm.arrowCongr (Equiv.refl D)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [← T.sum_comp (fun z => A (x ∘ e) z * B z (y ∘ e))]
  apply Finset.sum_congr rfl
  intro z _
  change A (x ∘ e) (z ∘ e) * B (z ∘ e) (y ∘ e) = _
  rw [ha,hb]

omit [DecidableEq D] [Fintype D] in
theorem bridge_sub {A B : Sq (Fin n → D)} (ha : SlotSymm A) (hb : SlotSymm B) :
    SlotSymm (A-B) := by
  intro x y e
  rw [Matrix.sub_apply,ha,hb,Matrix.sub_apply]

omit [DecidableEq D] in
theorem bridge_symbol_sub (A B : Sq (Fin n → D)) :
    Symbolic (A-B) = Symbolic A - Symbolic B := by
  simp only [Matrix.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

omit [Fintype D] in
theorem bridge_tens_unit (n : ℕ) : Tens n (1:Sq D) = 1 := by
  ext x y
  change (∏ i, (1:Matrix D D ℂ) (x i) (y i)) = (1:Matrix _ _ ℂ) x y
  rw [Matrix.one_apply]
  split
  · next h => simp [Matrix.one_apply,h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end LocalPolynomialInterpolation
