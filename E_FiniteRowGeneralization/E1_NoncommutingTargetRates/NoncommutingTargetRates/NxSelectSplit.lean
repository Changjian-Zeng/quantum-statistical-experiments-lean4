import NxSelectDegree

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


def selectPad {m K l : ℕ} (hl : l < K/3) (S : SlotSets m l) : SlotSets m (K/3) :=
  ⟨S.val,S.property.trans hl.le⟩

theorem select_pad_sum {Y : Type} [AddCommMonoid Y] (hl : l < K/3) (F : Ms → Y) :
    (∑ S : SlotSets m l, F (selectPad hl S)) =
      ∑ S : Ms, if S.val.card ≤ l then F S else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun S _ => selectPad hl S)
    (fun S h => ⟨S.val,(mem_filter.mp h).2⟩)
    (fun S _ => mem_filter.mpr ⟨mem_univ _,S.property⟩) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem select_drop_eq {Y : Type} [AddCommMonoid Y] (hl : l < K/3) (n : Ms → ℕ)
    (F : ∀ S, Fin (n S + 1) → Y) :
    (∑ S : SlotSets m l, F (selectPad hl S) 0) +
      (∑ S : Ms, ∑ i, if S.val.card ≤ l ∧ i.val = 0 then 0 else F S i) =
      ∑ S : Ms, ∑ i, F S i := by
  rw [select_pad_sum hl (fun S => F S 0),← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => F S i)]
  by_cases h : S.val.card ≤ l <;> simp [h]

theorem select_drop (hl : l < K/3) (n k : Ms → ℕ)
    (B : ∀ S, Fin (n S+1) → Fin (k S) → Matrix O W ℂ) :
    ∃ F : CPMap W O,
      ((∑ S : SlotSets m l, ∑ j, (B (selectPad hl S) 0 j)ᴴ * B (selectPad hl S) 0 j) +
        F.krausSum = ∑ S : Ms, ∑ i, ∑ j, (B S i j)ᴴ * B S i j) ∧
      ∀ u, F.kraus u = 0 ∨ ∃ S : Ms, ∃ i j, F.kraus u = B S i j ∧
        ¬ (S.val.card ≤ l ∧ i.val = 0) := by
  let Y := fun (S : Ms) (i : Fin (n S+1)) (j : Fin (k S)) =>
    if S.val.card ≤ l ∧ i.val = 0 then 0 else B S i j
  choose C hc hc' using fun S => select_stack (fun _ => k S) (Y S)
  obtain ⟨F,he,hf⟩ := select_blocks C
  refine ⟨F,?_,fun u => ?_⟩
  · refine Eq.trans ?_ (select_drop_eq hl n (fun S i => ∑ j, (B S i j)ᴴ * B S i j))
    apply congrArg (_ + ·)
    refine he.trans (sum_congr rfl fun S _ => (hc S).trans (sum_congr rfl fun i _ => ?_))
    by_cases h : S.val.card ≤ l ∧ i.val = 0 <;>
      simp only [Y,h,true_and,ite_true,ite_false,conjTranspose_zero,Matrix.mul_zero,sum_const_zero]
  obtain ⟨S,i,hi⟩ := hf u
  obtain ⟨j,v,hv⟩ := hc' S i
  rw [hi,hv]
  by_cases h : S.val.card ≤ l ∧ j.val = 0
  · exact Or.inl (ite_eq_left h)
  exact Or.inr ⟨S,j,v,ite_eq_right h,h⟩

end NoncommutingTargetRates
