import CentralTargetRates

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D B : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev SlotSets (m g : ℕ) := {s : Finset (Fin m) // s.card ≤ g}

def slotEmbed (s : Finset (Fin m)) (A : Sq (s → D)) : Sq (Fin m → D) :=
  Matrix.of fun x y => if ∀ j ∉ s, x j = y j then
    A (fun j => x j.val) (fun j => y j.val) else 0

def degreeSpace (D : Type) [DecidableEq D] (m g : ℕ) :
    Submodule ℂ (Sq (Fin m → D)) :=
  Submodule.span ℂ {K | ∃ s : Finset (Fin m), s.card ≤ g ∧ ∃ A : Sq (s → D), K = slotEmbed s A}

def slotDegree (g : ℕ) (K : Matrix (Fin m → D) ((Fin m → D) × B) ℂ) : Prop :=
  ∀ b : B, K.submatrix id (fun x => (x,b)) ∈ degreeSpace D m g

def krausDegree [Fintype B] [DecidableEq B] (g : ℕ)
    (W : CPMap ((Fin m → D) × B) (Fin m → D)) : Prop :=
  ∀ k, slotDegree g (W.kraus k)

def slotCount (m g d : ℕ) : ℕ := ∑ j ∈ range (g+1), Nat.choose m j * d^(2*j)

def maskCount (m g : ℕ) : ℕ := ∑ j ∈ range (2*g+1), Nat.choose m j

end NonorthogonalBalancing
