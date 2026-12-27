import NxSheet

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

open Filter
variable {T : Type} {V : T → Sq (U ⊕ Q)} {μ C ρ r τ β : ℝ}
local notation "D₀" => U ⊕ Q


variable {A : ∀ n, Sq (Fin n → U ⊕ Q)} {L : Sq (Fin m → U ⊕ Q)} {q : ℕ}
local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))
local notation "R" => Register m l Q


omit [Fintype U] [Fintype Q] in
theorem sheet_slots (A : ∀ n, Sq (Fin n → D₀)) (s : Sx) :
    SlotsOn s (localTerm A s) := by
  exact (degree_slots _ _).mpr
    ⟨(A s.card).submatrix (fun y => y ∘ localSort s) (fun y => y ∘ localSort s),rfl⟩

def DirectBranch (u : U) (V : T → Sq D₀) (K g l q : ℕ) (S : Finset (Fin m))
    (E : Sq W) : Prop :=
  ∃ F : CPMap W W, F.krausSum * OccupQ P S = E * OccupQ P S ∧
    (∀ k, F.kraus k ∈ degreeSpace D₀ m (K+g+3*q)) ∧
    (∀ k i, Tens m (V i) * F.kraus k * OccupQ P S * RareProj (V i) m l =
      F.kraus k * OccupQ P S * RareProj (V i) m l) ∧
    ∀ hs : S.card ≤ l, ∃ e : Fin F.krausLen ≃ (↥S → Q),
      ∀ j, F.kraus j * Occup P S =
        (SelectEncode Q m l u).submatrix (fun x => (x,(⟨⟨S,hs⟩,e j⟩ : Register m l Q))) id

theorem sheet_top (u : U) (g : ℕ) (A : ∀ n, Sq (Fin n → D₀))
    (hl : l < K/3) (ht : HighLayer P V m (K/3) l q (Real.exp (-μ*((K/3:ℕ):ℝ)/8)))
    (S : Sx) (hs : S.card = K/3) :
    DirectBranch u V K g l q S (SelectMain K g (fun x => localTerm A x.2) S) := by
  obtain ⟨F,hF,hd,hz⟩ := ht.main g (fun x => localTerm A x.2) hs
  refine ⟨F,by rw [hF],fun k => select_degree_mono (by omega) (hd k),hz,?_⟩
  intro e
  omega

end NoncommutingTargetRates
