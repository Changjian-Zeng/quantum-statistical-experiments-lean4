import NxLowCodeEncode

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
local notation "R" => Register m l Q
local notation "Sp" => Sparse m l U Q


theorem low_code_mul (u : U) (S : Finset (Fin m)) (L : Sq W)
    (hp : L * Tens m P = Tens m P) (z : S → Q) :
    L * LowPick u S z * Occup P S = LowPick u S z * Occup P S := by
  have he := low_code_fix u S z
  rw [Matrix.mul_assoc]
  refine (congrArg (L * ·) he.symm).trans ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp,he]

theorem low_code (u : U) (S : Finset (Fin m)) (hl : S.card ≤ l) (L : Sq W)
    (hp : L * Tens m P = Tens m P) :
    ∃ e : Fin (LowMap u S L).krausLen ≃ (↥S → Q),
      ∀ j, (LowMap u S L).kraus j * Occup P S =
        (SelectEncode Q m l u).submatrix (fun x => (x,(⟨⟨S,hl⟩,e j⟩ : R))) id := by
  let e := (Fintype.equivFin (↥S → Q)).symm
  refine ⟨e,fun j => ?_⟩
  have hh := (low_code_mul u S L hp (e j)).trans (low_code_select u S hl (e j))
  dsimp only [e] at hh ⊢
  exact hh

end NoncommutingTargetRates
