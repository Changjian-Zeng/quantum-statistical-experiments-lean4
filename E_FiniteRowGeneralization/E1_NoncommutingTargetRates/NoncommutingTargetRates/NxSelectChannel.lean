import NxSelectUnit

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {Q : Type} [Fintype Q] [DecidableEq Q]

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))
local notation "R" => Register m l Q


theorem select_channel [Nonempty D] (h : Bx) (hp : P * P = P) (ha : Pᴴ = P)
    (hlow : l < K/3)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P x.2 = A x)
    (L : Ms → CPMap W W) (hl : ∀ S, (L S).krausSum * OccupQ P S.val =
      SelectMain K g A S.val * OccupQ P S.val)
    (T : ∀ J : Js, Is J → CPMap W W)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P J.val =
      SelectTest K g b r A J.val i * OccupQ P J.val)
    (B : Matrix (W × R) W ℂ)
    (he : ∀ S : Ms, ∀ hs : S.val.card ≤ l,
      ∃ e : Fin (L S).krausLen ≃ (↥S.val → Q),
        ∀ j, (L S).kraus j * Occup P S.val =
          B.submatrix (fun x => (x,(⟨⟨S.val,hs⟩,e j⟩ : R))) id)
    {I : Type} (Z : I → Sq D) (hv : ∀ i, Commute P (Z i))
    (hlz : ∀ i S j, Tens m (Z i) * (L S).kraus j * OccupQ P S.val * RareProj (Z i) m l =
      (L S).kraus j * OccupQ P S.val * RareProj (Z i) m l)
    (htz : ∀ i J t j, Tens m (Z i) * (T J t).kraus j * OccupQ P J.val * RareProj (Z i) m l =
      (T J t).kraus j * OccupQ P J.val * RareProj (Z i) m l)
    {q : ℕ} (hld : ∀ S j, (L S).kraus j ∈ degreeSpace D m (K+g+3*q))
    (htd : ∀ J t j, (T J t).kraus j ∈ degreeSpace D m (K+3*q)) :
    ∃ F : CPTPMap (Space m D Unit) (Space m D R),
      KrausDegree (K+2*(K+h.d)+2+g+3*q) F.toCPMap ∧
      (∀ i k, (Tens m (Z i) ⊗ₖ (1:Sq R)) * F.kraus k * (RareProj (Z i) m l ⊗ₖ (1:Sq Unit)) =
        F.kraus k * (RareProj (Z i) m l ⊗ₖ (1:Sq Unit))) ∧
      ∀ X, F.apply ((RareProj P m l * X * (RareProj P m l)ᴴ) ⊗ₖ (1:Sq Unit)) =
        B * X * Bᴴ := by
  obtain ⟨F,hF,hn,hB,hF'⟩ := select_coherent h hp ha hlow A hc hf L hl T ht B he
  refine ⟨SelectUnit F,?_,?_,select_unit_exact F _ B hn hB hF'⟩
  · intro k o u
    change (F.kraus k).submatrix (fun x => (x,o)) id ∈ DimLow m D (K+2*(K+h.d)+2+g+3*q)
    rw [← degree_space]
    rcases hF k o with hx | hx
    · rw [hx]
      exact Submodule.zero_mem _
    exact hx.degree_plain hp ha hld htd
  intro i
  refine select_unit_safe F (Tens m (Z i)) (RareProj (Z i) m l) ?_
  intro k o
  rcases hF k o with hx | hx
  · rw [hx,Matrix.mul_zero]
  exact hx.safe hp ha _ (hv i) l (hlz i) (htz i)

end NoncommutingTargetRates
