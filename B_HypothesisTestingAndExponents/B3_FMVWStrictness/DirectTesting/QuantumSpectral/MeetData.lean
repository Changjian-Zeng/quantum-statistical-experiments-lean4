import QuantumSpectral.GroupsEndpoint

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius

structure MeetDecay (P Q R : Space d) (c : ℝ) : Prop where
  pr : P * R = R
  qr : Q * R = R
  rp : R * P = R
  rq : R * Q = R
  smallP : ∀ Y, ‖P * Y‖ ≤ ‖Y‖
  smallQ : ∀ Y, ‖Q * Y‖ ≤ ‖Y‖
  smallR : ∀ Y, ‖R * Y‖ ≤ ‖Y‖
  rate : ∀ (n : ℕ) Y, ‖(P*Q)^n * Y - R*Y‖ ≤ c^n * ‖Y‖
  flip : ∀ (n : ℕ) Y, ‖(Q*P)^n * Y - R*Y‖ ≤ c^n * ‖Y‖

def singleSet (B : Space d) := gramSet (flatStates d ∪ {B})

end QuantumSpectral
