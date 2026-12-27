import NxSelectMerge
import NxSelectTest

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


omit [DecidableEq Q] [DecidableEq D] in
theorem select_record_gram (n : SlotSets m l → ℕ)
    (e : ∀ S, Fin (n S) ≃ (↥S.val → Q)) (K : ∀ S, Fin (n S) → Sq W) :
    (∑ i : R, (K i.1 ((e i.1).symm i.2))ᴴ * K i.1 ((e i.1).symm i.2)) =
      ∑ S : SlotSets m l, ∑ j, (K S j)ᴴ * K S j := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun S _ => ?_
  exact (e S).symm.sum_comp (fun j => (K S j)ᴴ * K S j)

theorem select_head_mul (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hlow : l < K/3)
    (L : Ms → CPMap W W) (S : SlotSets m l) (j : Fin (L (selectPad hlow S)).krausLen) :
    SelectHead h P L hlow S j * RareProj P m l =
      (L (selectPad hlow S)).kraus j * Occup P S.val := by
  dsimp only
  have hh := select_low_rare h hp ha hlow S.val 0
  simp only [S.property,Fin.val_zero,and_self,ite_true] at hh
  rw [Matrix.mul_assoc]
  exact congrArg ((L (selectPad hlow S)).kraus j * ·) hh

omit [DecidableEq Q] in
theorem select_head (h : Bx) (hp : P * P = P) (ha : Pᴴ = P) (hlow : l < K/3)
    (L : Ms → CPMap W W) (T : ∀ J : Js, Is J → CPMap W W)
    (B : Matrix (W × R) W ℂ)
    (he : ∀ S : Ms, ∀ hs : S.val.card ≤ l,
      ∃ e : Fin (L S).krausLen ≃ (↥S.val → Q),
        ∀ j, (L S).kraus j * Occup P S.val =
          B.submatrix (fun x => (x,(⟨⟨S.val,hs⟩,e j⟩ : R))) id) :
    ∃ H : R → Sq W,
      (∑ i, (H i)ᴴ * H i) = (∑ S : SlotSets m l, ∑ j,
        (SelectHead h P L hlow S j)ᴴ * SelectHead h P L hlow S j) ∧
      (∀ i, SelectPath h P L T (H i)) ∧ SelectRows H * RareProj P m l = B := by
  choose e he' using fun S : SlotSets m l => he (selectPad hlow S) S.property
  let H := fun i : R => SelectHead h P L hlow i.1 ((e i.1).symm i.2)
  refine ⟨H,?_,?_,?_⟩
  · have hg := select_record_gram (m := m) (l := l) (D := D) (Q := Q)
      (fun S => (L (selectPad hlow S)).krausLen) e (SelectHead h P L hlow)
    dsimp only [H] at hg ⊢
    exact hg
  · exact fun i => Or.inl ⟨selectPad hlow i.1,0,(e i.1).symm i.2,rfl⟩
  have hh (i : R) : H i * RareProj P m l = B.submatrix (fun x => (x,i)) id := by
    have hm := select_head_mul h hp ha hlow L i.1 ((e i.1).symm i.2)
    have hu := he' i.1 ((e i.1).symm i.2)
    refine hm.trans (hu.trans ?_)
    exact congrArg (fun z : ↥(selectPad hlow i.1).val → Q =>
      B.submatrix (fun x => (x,(⟨i.1,z⟩ : R))) id) ((e i.1).apply_symm_apply i.2)
  rw [select_rows_mul]
  ext ⟨x,i⟩ y
  exact congrArg (fun M : Sq W => M x y) (hh i)

end NoncommutingTargetRates
