import NxSelectPost

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m K g d l : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {P V : Sq D} {b r : ℝ}

local notation "W" => Fin m → D
local notation "Sx" => Finset (Fin m)
local notation "Bx" => CountSelector (Fin m) m K g b r

variable {O : Type} [Fintype O] [DecidableEq O] 

local notation "Ms" => SlotSets m (K/3)
local notation "Js" => CountBlock (Fin m) K
local notation "Is" => (fun J : Js => CountIndex (countPairs J.val (K/3) g))


def SelectPath (h : Bx) (P : Sq D) (L : Ms → CPMap W O) (T : ∀ J : Js, Is J → CPMap W O)
    (M : Matrix O W ℂ) : Prop :=
  (∃ S : Ms, ∃ i j, M = (L S).kraus j * OccupSum P (h.main.col S.val i)) ∨
  (∃ J : Js, ∃ i j u, M = Real.sqrt (m.choose K : ℝ)⁻¹ •
    ((T J i).kraus u * OccupSum P ((h.tests.cols J).col i j)))

theorem select_physical (h : Bx) (hp : P * P = P) (ha : Pᴴ = P)
    (A : Sx × Sx → Sq W)
    (hc : ∀ x ∈ countPairs univ (K/3) g, ∀ U : Sx, Commute (A x) (Occup P U))
    (hf : ∀ x ∈ countPairs univ (K/3) g, A x * OccupQ P x.2 = A x)
    (L : Ms → CPMap W O) (hl : ∀ S, (L S).krausSum * OccupQ P S.val =
      SelectMain K g A S.val * OccupQ P S.val)
    (T : ∀ J : Js, Is J → CPMap W O)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P J.val =
      SelectTest K g b r A J.val i * OccupQ P J.val) :
    ∃ F : CPTPMap W O, ∀ k, SelectPath h P L T (F.kraus k) := by
  obtain ⟨F,hF,hF'⟩ := select_main_post h hp A L hl
  obtain ⟨G,hG,hG'⟩ := select_test_post h hp A T ht
  have hh : F.krausSum + (m.choose K : ℝ)⁻¹ • G.krausSum = 1 := by
    rw [hF,hG,select_group]
    exact select_balance h hp ha A hc hf
  obtain ⟨C,hC⟩ := select_join F G _ (by positivity) hh
  refine ⟨C,fun k => ?_⟩
  rcases hC k with ⟨i,hi⟩ | ⟨i,hi⟩
  · obtain ⟨S,j,u,hu⟩ := hF' i
    exact Or.inl ⟨S,j,u,hi.trans hu⟩
  obtain ⟨J,j,u,w,hw⟩ := hG' i
  exact Or.inr ⟨J,j,u,w,hi.trans (congrArg (Real.sqrt (m.choose K : ℝ)⁻¹ • ·) hw)⟩

end NoncommutingTargetRates
