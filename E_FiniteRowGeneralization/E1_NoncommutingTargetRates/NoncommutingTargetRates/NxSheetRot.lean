import NxSheetMain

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


theorem sheet_rot (u : U) (w : HighPair P V) (h : Sheet V l g β A L) (hu : 0 ≤ μ)
    (H : CountSelector (Fin m) m K g β μ)
    (hl : l < K/3) (ht : HighLayer P V m (K/3) l q (Real.exp (-μ*((K/3:ℕ):ℝ)/8)))
    (hk : HighLayer P V m K l q (Real.exp (-μ*K/8)))
    (hd : K+2*(K+H.d)+2+g+3*q ≤ d) : RotAt u V m l d := by
  choose F he hf hz hc using sheet_main u w h hl ht
  choose G he' hf' hz' using sheet_high u h hu H hk
  have hv (i : T) := select_commute w.star (w.rows i) (w.common i)
  have hdeg (J : Js) (i : Is J) (k : Fin (G J i).krausLen) :
      (G J i).kraus k ∈ degreeSpace D₀ m (K+3*q) := by
    have hh := hf' J i k
    rwa [(mem_powersetCard.mp J.property).2] at hh
  obtain ⟨M,hM,h₀,h₁⟩ := select_encode_channel H u hl (fun x => localTerm A x.2)
    (fun x _ => h.comm x.2) (fun x _ => h.fixed x.2) F he G
    (fun J i => by rw [he' J i]) hc V hv (fun i S k => hz S k i)
    (fun i J t k => hz' J t k i) hf hdeg
  refine ⟨M,?_,h₀,h₁⟩
  rw [degree_side] at hM ⊢
  exact fun k i j => select_degree_mono hd (hM k i j)

end NoncommutingTargetRates
