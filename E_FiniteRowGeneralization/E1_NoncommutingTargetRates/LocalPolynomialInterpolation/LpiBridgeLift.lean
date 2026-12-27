import LpiBridgeSymm

namespace LocalPolynomialInterpolation
open Finset MvPolynomial SymmetricCondition

open Matrix QuantumCommon BlockDiagMemory QCert DirectionalCalibration CentralTargetRates
open SupportCompletion NonorthogonalBalancing
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

theorem bridge_zero (A : Sq (Fin 0 → D)) (he : Symbolic A = 1) : A = 1 := by
  have h (B : Sq (Fin 0 → D)) : SlotSymm B := by
    intro x y e
    rw [Subsingleton.elim (x ∘ e) x,Subsingleton.elim (y ∘ e) y]
  apply symbol_injective (h _) (h _)
  rw [he]
  simp [Matrix.one_apply]

theorem bridge_sand {Q : Sq D} (hq : Q*Q=Q) {A : Sq (Fin n → D)} (ha : SlotSymm A)
    (hs : Sand Q Q (Symbolic A) = Symbolic A) :
    Tens n Q * A = A ∧ A * Tens n Q = A := by
  rw [sand_symbol] at hs
  have h := symbol_injective (bridge_mul (bridge_mul (bridge_tens Q) ha)
    (bridge_tens Q)) ha hs
  constructor
  · conv_lhs => rhs; rw [← h]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← tens_mul,hq,h]
  conv_lhs => lhs; rw [← h]
  rw [Matrix.mul_assoc,← tens_mul,hq,h]

theorem bridge_lift_mass {Q : Sq D} (hq : Q*Q=Q) (g : ℕ → Pol)
    (hg : ∀ n, (g n).IsHomogeneous n) (hg0 : g 0 = 1) (hs : ∀ n, Sand Q Q (g n) = g n) :
    ∃ B : ∀ n, Sq (Fin n → D), B 0 = 1 ∧ (∀ n, SlotSymm (B n)) ∧
      (∀ n, Symbolic (B n) = g n) ∧ (∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) ∧
      ∀ n, ‖B n‖ ≤ Mass (Scale 1) (g n) := by
  choose B hB he hm using fun n => symbol_lift_mass (hg n)
  refine ⟨B,bridge_zero _ ((he 0).trans hg0),hB,he,fun n => bridge_sand hq (hB n) ?_,hm⟩
  rw [he,hs]

theorem bridge_lift {Q : Sq D} (hq : Q*Q=Q) (g : ℕ → Pol)
    (hg : ∀ n, (g n).IsHomogeneous n) (hg0 : g 0 = 1) (hs : ∀ n, Sand Q Q (g n) = g n) :
    ∃ B : ∀ n, Sq (Fin n → D), B 0 = 1 ∧ (∀ n, SlotSymm (B n)) ∧
      (∀ n, Symbolic (B n) = g n) ∧ (∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) ∧
      ∀ n, ‖B n‖ ≤ (Fintype.card D + 1:ℝ)^n * Mass (Scale 1) (g n) := by
  obtain ⟨B,hb,hB,he,hq',hm⟩ := bridge_lift_mass hq g hg hg0 hs
  refine ⟨B,hb,hB,he,hq',fun n => (hm n).trans ?_⟩
  exact le_mul_of_one_le_left ((norm_nonneg _).trans (hm n))
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end LocalPolynomialInterpolation
