import QuantumSpectral.Basic
import ZeroInterDuality.Basic
import Mathlib.Topology.Path

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

abbrev Space (m : ℕ) := Mat (Fin m)
variable {m : ℕ}

inductive Poly : (Space m → ℂ) → Prop
  | const (c : ℂ) : Poly (fun _ => c)
  | entry (i j : Fin m) : Poly (fun Z => Z i j)
  | add {f g : Space m → ℂ} : Poly f → Poly g → Poly (fun Z => f Z + g Z)
  | mul {f g : Space m → ℂ} : Poly f → Poly g → Poly (fun Z => f Z * g Z)

def hull (S : Set (Space m)) : Set (Space m) :=
  {Z | ∀ f : Space m → ℂ, Poly f → ∀ b : ℝ, (∀ W ∈ S, ‖f W‖ ≤ b) → ‖f Z‖ ≤ b}

def Thick (S : Set (Space m)) (a : ℝ) (W : Set (Space m)) : Prop :=
  ∀ Z ∈ S, ∀ D ∈ W, (a : ℂ) • Z + D ∈ S

def ballLeft (P : Space m) : Set (Space m) := {Z | ∃ U : Space m, sq U ≤ 1 ∧ Z = P * U}
def ballRight (Q : Space m) : Set (Space m) := {Z | ∃ U : Space m, sq U ≤ 1 ∧ Z = U * Q}

def evalWord (n : ℕ) (X : Space (m^n)) (Z : Space m) : ℂ :=
  (Xᴴ * matTensorPow Z n).trace

def SlicePath (A B : Set (Space m)) (t : ℝ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, ∃ γ : Path x y,
    ∀ s, γ s ∈ hull (A ∪ B) ∧ (γ s).trace = (t:ℂ)

end QuantumSpectral
