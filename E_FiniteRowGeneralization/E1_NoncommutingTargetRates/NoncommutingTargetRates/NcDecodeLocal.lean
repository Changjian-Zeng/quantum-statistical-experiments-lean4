import NcDecodeSwap
import NcDecodeMatrix

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

def SlotsOn [DecidableEq D] (S : Finset (Fin m))
    (M : Matrix (Fin m → D) (Fin m → D) ℂ) : Prop :=
  ∃ A : Matrix (↥S → D) (↥S → D) ℂ, ∀ y x,
    M y x = A (y ∘ Subtype.val) (x ∘ Subtype.val) *
      ∏ i ∈ Sᶜ, if y i = x i then (1:ℂ) else 0

def tapeOn (h : D) (S : Finset (Fin m)) (x : ↥S → D) (j : Fin l) : D :=
  if hj : j.val < S.card then x (S.orderIsoOfFin rfl ⟨j.val,hj⟩) else h

theorem sparseTape_on (h : D) (S : Finset (Fin m)) (w : Fin m → D) :
    (sparseTape h S w : Fin l → D) = tapeOn h S (w ∘ Subtype.val) := by
  funext j
  unfold tapeOn sparseTape
  split <;> rfl

theorem sparseWrite_iff (r : Register m l Q) (x y : Fin m → U ⊕ Q) :
    y = sparseWrite r x ↔
      y ∘ (Subtype.val : ↥r.1.val → Fin m) = Sum.inr ∘ r.2 ∧ ∀ i ∈ r.1.valᶜ, y i = x i := by
  constructor
  · rintro rfl
    constructor
    · funext j
      simp [sparseWrite,j.property]
    · intro i hi
      simp [sparseWrite,mem_compl.mp hi]
  · rintro ⟨ha,hb⟩
    funext i
    by_cases hi : i ∈ r.1.val
    · simpa [sparseWrite,hi] using congrFun ha ⟨i,hi⟩
    · simpa [sparseWrite,hi] using hb i (mem_compl.mpr hi)

theorem slots_diag [DecidableEq D] (S : Finset (Fin m)) (x y : Fin m → D) :
    (∏ i ∈ S, if y i = x i then (1:ℂ) else 0) =
      if (∀ i ∈ S, y i = x i) then 1 else 0 := by
  by_cases hv : ∀ i ∈ S, y i = x i
  · rw [ite_eq_left hv,prod_eq_one (fun i hi => ite_eq_left (hv i hi))]
  · rw [ite_eq_right hv]
    push Not at hv
    obtain ⟨i,hi,he⟩ := hv
    exact prod_eq_zero hi (ite_eq_right he)

theorem sparseExtend_local [DecidableEq U] [DecidableEq Q] (h : U ⊕ Q)
    (r : Register m l Q) (e : Fin l → U ⊕ Q) :
    SlotsOn r.1.val (Matrix.of fun y x => BMat (sparseExtend h r) (y,e) x) := by
  refine ⟨Matrix.of (fun y x =>
    if y = Sum.inr ∘ r.2 ∧ e = tapeOn h r.1.val x then (1:ℂ) else 0),?_⟩
  intro y x
  simp only [of_apply,sparseExtend,Prod.mk.injEq,sparseWrite_iff,sparseTape_on,slots_diag]
  have hh (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
      (if (A ∧ B) ∧ C then (1:ℂ) else 0) =
        (if A ∧ C then 1 else 0) * (if B then 1 else 0) := by
    by_cases hB : B <;> simp [hB]
  exact hh _ _ _

end NoncommutingTargetRates
