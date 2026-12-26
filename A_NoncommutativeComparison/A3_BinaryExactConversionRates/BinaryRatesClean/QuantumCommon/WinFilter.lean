import QuantumCommon.WinProj
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {U V D : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {A : Sq U} {J : Matrix U Unit ℂ} {B : Sq V} {L : Matrix V Unit ℂ}

def WinTable (A : Sq U) (J : Matrix U Unit ℂ) (B : Sq V) (L : Matrix V Unit ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ a w : Fin m → ℝ, winTbl A J B L a w

theorem winRead_zero (A : Sq U) (hJ : Jᴴ * J = 1) : winRead A J 0 = 1 := by
  simp [winRead,hJ]

variable [Fintype D] {a w : D → ℝ}

theorem winTable_card [Nonempty D] (h : winTbl A J B L a w) :
    WinTable A J B L (Fintype.card D) := by
  let e := (Fintype.equivFin D).symm
  refine ⟨Fintype.card_pos,a ∘ e,w ∘ e,fun i => h.pos _,fun i => h.weight _,?_⟩
  intro v hv
  have he := h.test v hv
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e (fun i => w i * winRead A J (v*a i))] at he
  exact he

theorem winFilter (hJ : Jᴴ * J = 1) (hL : Lᴴ * L = 1)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (h : ∃ i, 0 < a i ∧ 0 < w i)
    (ht : ∀ v : ℝ, 0 < v → (∑ i, w i * winRead B L (v*a i)) ≤
      ∑ i, w i * winRead A J (v*a i)) :
    ∃ m, m ≤ Fintype.card D ∧ WinTable A J B L m := by
  classical
  let p := fun i => 0 < a i ∧ 0 < w i
  obtain ⟨i,hi⟩ := h
  have hn : Nonempty {i // p i} := ⟨⟨i,hi⟩⟩
  refine ⟨_,Fintype.card_subtype_le p,winTable_card
    (a := fun i : {i // p i} => a i) (w := fun i : {i // p i} => w i)
    ⟨fun i => i.2.1,fun i => i.2.2,?_⟩⟩
  intro v hv
  let f := fun i => w i * winRead A J (v*a i) - w i * winRead B L (v*a i)
  have h0 (i) (hpi : ¬ p i) : f i = 0 := by
    rcases (ha i).eq_or_lt with e|e
    · simp [f,← e,winRead_zero A hJ,winRead_zero B hL]
    · have hwi : w i = 0 := (hw i).eq_or_lt.resolve_right (fun l => hpi ⟨e,l⟩) |>.symm
      simp [f,hwi]
  rw [← sub_nonneg,← Finset.sum_sub_distrib]
  change 0 ≤ ∑ i : {i // p i}, f i
  have he : (∑ i : {i // p i}, f i) = ∑ i, f i := by
    apply Fintype.sum_of_injective (fun i : {i // p i} => (i:D)) Subtype.val_injective
    · intro i hi
      exact h0 i (fun h' => hi ⟨⟨i,h'⟩,rfl⟩)
    · intro i; rfl
  rw [he]
  simpa only [f,Finset.sum_sub_distrib] using sub_nonneg.mpr (ht v hv)
end QuantumCommon
