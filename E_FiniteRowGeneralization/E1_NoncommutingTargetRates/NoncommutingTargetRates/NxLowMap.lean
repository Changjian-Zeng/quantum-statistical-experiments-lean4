import NxLowEffect
import NxSelectRare
import LocalPolynomialInterpolation

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l b : ℕ} {D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
local notation "Sx" => Finset (Fin m)
local notation "W" => Fin m → U ⊕ Q
local notation "P" => FloorP U Q
open LocalPolynomialInterpolation

scoped notation "LowMap" => (fun {m : ℕ} {U Q : Type}
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q] (u : U) (S : Finset (Fin m))
    (L : Sq (Fin m → U ⊕ Q)) =>
    CPMap.mk (idx₁ := Fin m → U ⊕ Q) (idx₂ := Fin m → U ⊕ Q)
      (Fintype.card (S → Q))
      (fun j => L * LowPick u S ((Equiv.symm (Fintype.equivFin (S → Q))) j)))

theorem low_map_gram (u : U) (S : Sx) (A : ∀ n, Sq (Fin n → U ⊕ Q))
    (ha : ∀ t : Sx, (localTerm A t)ᴴ = localTerm A t)
    (hq : ∀ t : Sx, localTerm A t * OccupQ P t = localTerm A t)
    (L : Sq W)
    (he : Lᴴ * L - 1 = ∑ t : Sx with 0 < t.card ∧ t.card ≤ g, localTerm A t)
    (hs : S.card < K/3) :
    (LowMap u S L).krausSum * OccupQ P S =
      SelectMain K g (fun x => localTerm A x.2) S * OccupQ P S := by
  let e := (Fintype.equivFin (S → Q)).symm
  have h : (LowMap u S L).krausSum =
      ∑ z : S → Q, (L * LowPick u S z)ᴴ * (L * LowPick u S z) :=
    e.sum_comp (fun z => (L * LowPick u S z)ᴴ * (L * LowPick u S z))
  rw [h]
  simp only [low_slide u S _ A ha hq L he hs,← Matrix.mul_sum,low_pick_gram]
  rw [Matrix.mul_assoc,occup_q_union (floor_p_idem U Q),Finset.union_idempotent]

theorem low_degree (u : U) (S : Sx) {L : Sq W} (hl : L ∈ degreeSpace (U ⊕ Q) m b)
    (j : Fin (LowMap u S L).krausLen) :
    (LowMap u S L).kraus j ∈ degreeSpace (U ⊕ Q) m (S.card+b) := by
  let _ : Nonempty (U ⊕ Q) := ⟨Sum.inl u⟩
  let z := (Fintype.equivFin (S → Q)).symm j
  change L * LowPick u S z ∈ _
  rw [Nat.add_comm,low_pick_slot]
  exact degree_mul hl (slotEmbed_mem _ le_rfl _)

theorem low_legal (u : U) (S : Sx) {V : Sq (U ⊕ Q)} (hv : V * P = P)
    (hi : V*V = V) (ha : Vᴴ = V) {L : Sq W}
    (h : Tens m V * L * RareProj V m l = L * RareProj V m l)
    (j : Fin (LowMap u S L).krausLen) :
    Tens m V * (LowMap u S L).kraus j * OccupQ P S * RareProj V m l =
      (LowMap u S L).kraus j * OccupQ P S * RareProj V m l := by
  let z := (Fintype.equivFin (S → Q)).symm j
  let R := RareProj V m l
  let X := LowPick u S z
  have he : R * X * R = X * R := low_pick_rare u hv hi S z l
  have hd : R * OccupQ P S * R = OccupQ P S * R :=
    select_rare_fix (d := S.card) (Submodule.subset_span ⟨S,le_rfl,rfl⟩)
      (select_commute (floor_p_adj U Q) ha hv) l
  change Tens m V * (L * X) * OccupQ P S * R = L * X * OccupQ P S * R
  have hf : Tens m V * L * (X * R) = L * (X * R) := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc,Matrix.mul_assoc,he,← Matrix.mul_assoc R X,he]
  simp only [Matrix.mul_assoc] at hf ⊢
  rw [← hd]
  simp only [← Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc] at hf
  rw [hf]

end NoncommutingTargetRates
