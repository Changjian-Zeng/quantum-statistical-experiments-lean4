import NxSheetHigh
import NxLowCode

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


theorem sheet_main (u : U) (w : HighPair P V) (h : Sheet V l g β A L)
    (hl : l < K/3) (ht : HighLayer P V m (K/3) l q (Real.exp (-μ*((K/3:ℕ):ℝ)/8)))
    (S : Ms) :
    DirectBranch u V K g l q S.val (SelectMain K g (fun x => localTerm A x.2) S.val) := by
  rcases S.property.eq_or_lt with hs | hs
  · exact sheet_top u g A hl ht S.val hs
  refine ⟨LowMap u S.val L, low_map_gram u S.val A h.star h.fixed L h.gram hs,?_,?_,?_⟩
  · intro k
    exact select_degree_mono (by omega) (low_degree u S.val h.deg k)
  · exact fun k i => low_legal u S.val (w.common i) (w.square i) (w.rows i) (h.legal i) k
  exact fun e => low_code u S.val e L h.constant

theorem sheet_high (u : U) (h : Sheet V l g β A L) (hu : 0 ≤ μ)
    (H : CountSelector (Fin m) m K g β μ)
    (hk : HighLayer P V m K l q (Real.exp (-μ*K/8))) (J : Js)
    (i : CountIndex (countPairs J.val (K/3) g)) :
    HighBranch P V J.val l q (SelectTest K g β μ (fun x => localTerm A x.2) J.val i) := by
  let _ : Nonempty D₀ := ⟨Sum.inl u⟩
  exact hk.test H (fun x => localTerm A x.2) (fun x _ => h.star x.2)
    (fun x _ => h.norm x.2) (fun x _ => sheet_slots A x.2) hu J i

end NoncommutingTargetRates
