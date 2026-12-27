import NxSelectPack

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

theorem select_off_post {n : ℕ} (hp : P * P = P) (S : Sx) (f : Fin n → Sx → ℝ)
    (h : ∀ i U, ¬ S ⊆ U → f i U = 0) (L : CPMap W O) (E : Sq W)
    (he : L.krausSum * OccupQ P S = E * OccupQ P S) :
    ∃ F : CPMap W O, F.krausSum = SelectGram P f E ∧
      ∀ k, ∃ i j, F.kraus k = L.kraus j * OccupSum P (f i) := by
  let M := fun i => OccupSum P (f i)
  have hm (i : Fin n) : OccupQ P S * M i = M i := (occup_q_fix hp S (f i) (h i)).1
  have hb := select_pre L M (OccupQ P S) E he hm
  dsimp only [M] at hb ⊢
  exact hb

theorem select_main_post (h : Bx) (hp : P * P = P) (A : Sx × Sx → Sq W)
    (L : Ms → CPMap W O) (hl : ∀ S, (L S).krausSum * OccupQ P S.val =
      SelectMain K g A S.val * OccupQ P S.val) :
    ∃ F : CPMap W O, F.krausSum =
        (∑ S : Ms, SelectGram P (h.main.col S.val) (SelectMain K g A S.val)) ∧
      ∀ k, ∃ S : Ms, ∃ i j, F.kraus k = (L S).kraus j * OccupSum P (h.main.col S.val i) := by
  choose B hb hb' using fun S : Ms => select_off_post hp S.val (h.main.col S.val)
    (h.main.off S.val) (L S) (SelectMain K g A S.val) (hl S)
  obtain ⟨F,he,hF⟩ := select_blocks B
  refine ⟨F,he.trans (sum_congr rfl fun S _ => hb S),fun k => ?_⟩
  obtain ⟨S,i,hi⟩ := hF k
  obtain ⟨j,u,hu⟩ := hb' S i
  exact ⟨S,j,u,hi.trans hu⟩

theorem select_test_post (h : Bx) (hp : P * P = P) (A : Sx × Sx → Sq W)
    (T : ∀ J : Js, Is J → CPMap W O)
    (ht : ∀ J i, (T J i).krausSum * OccupQ P J.val =
      SelectTest K g b r A J.val i * OccupQ P J.val) :
    ∃ F : CPMap W O, F.krausSum =
        (∑ J : Js, ∑ i, SelectGram P ((h.tests.cols J).col i) (SelectTest K g b r A J.val i)) ∧
      ∀ k, ∃ J : Js, ∃ i j u, F.kraus k =
        (T J i).kraus u * OccupSum P ((h.tests.cols J).col i j) := by
  choose B hb hb' using fun (J : Js) (i : Is J) => select_off_post hp J.val
    ((h.tests.cols J).col i) ((h.tests.cols J).off i) (T J i)
    (SelectTest K g b r A J.val i) (ht J i)
  choose C hc hc' using fun J => select_blocks (B J)
  obtain ⟨F,he,hF⟩ := select_blocks C
  refine ⟨F,he.trans (sum_congr rfl fun J _ => (hc J).trans
    (sum_congr rfl fun i _ => hb J i)),fun k => ?_⟩
  obtain ⟨J,i,hi⟩ := hF k
  obtain ⟨j,u,hu⟩ := hc' J i
  obtain ⟨v,w,hw⟩ := hb' J j u
  exact ⟨J,j,v,w,hi.trans (hu.trans hw)⟩

end NoncommutingTargetRates
