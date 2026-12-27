import LpiEffResult

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {u g : ℕ} {A B : ∀ n, Sq (Fin n → D)} {H : Sq D}

theorem selector_term (hh : H*H=H)
    (hs : ∀ j, (A j)ᴴ = A j)
    (ha : ∀ j, Tens j (1-H) * A j = A j ∧ A j * Tens j (1-H) = A j)
    (s : Finset (Fin u)) :
    (localTerm A s)ᴴ = localTerm A s ∧ ‖localTerm A s‖ ≤ ‖A s.card‖ ∧
    localTerm A s * SlotTensor (fun j => if j ∈ s then 1-H else 1) = localTerm A s ∧
    ∀ t : Finset (Fin u), Commute (localTerm A s)
      (SlotTensor (fun j => if j ∈ t then 1-H else H)) := by
  refine ⟨?_,eff_lift_norm s (localSort s) _,(eff_term_fix ha s).2,?_⟩
  · change (effLift s (localSort s) (A s.card))ᴴ = _
    rw [← eff_lift_star,hs]
    rfl
  intro t
  let Q := 1-H
  have hq : Q*H=0 := by simp [Q,Matrix.sub_mul,hh]
  have he : H*Q=0 := by simp [Q,Matrix.mul_sub,hh]
  have hi : Q*Q=Q := by rw [show Q*Q=Q*(1-H) from rfl,Matrix.mul_sub,Matrix.mul_one,hq,sub_zero]
  have e : SlotTensor (fun j => if j ∈ t then 1-H else H) = effMask Q t * effMask H tᶜ := by
    unfold effMask
    rw [slot_tensor_mul]
    congr 1
    funext j
    by_cases h : j ∈ t <;> simp [h,Q]
  rw [e]
  exact (Commute.mul_right (show Commute (localTerm A s) (effMask Q t) from
    (eff_term_comm hi ha s t).symm) (show Commute (localTerm A s) (effMask H tᶜ) from
    (eff_term_other hq he ha s tᶜ).symm))


end LocalPolynomialInterpolation
