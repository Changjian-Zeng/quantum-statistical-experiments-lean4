import CbsBase

namespace CriticalBlockStructure
open QuantumCommon

/-- Feasible blocks with coordinatewise addition. -/
def blockMonoid (F : ℕ → ℕ → Prop) (hs : BlockStable F) : AddSubmonoid (ℕ × ℕ) where
  carrier := {x | F x.1 x.2}
  zero_mem' := hs.empty 0
  add_mem' := fun hx hy => hs.add hx hy

variable {F : ℕ → ℕ → Prop}

@[simp] theorem mem_blockMonoid (hs : BlockStable F) (x : ℕ × ℕ) :
    x ∈ blockMonoid F hs ↔ F x.1 x.2 := Iff.rfl

/-- The universal property in Generated is exactly finite generation of
the additive submonoid of feasible pairs. -/
theorem generated_iff_fg (hs : BlockStable F) : Generated F ↔ (blockMonoid F hs).FG := by
  rw [AddSubmonoid.fg_iff]
  constructor
  · rintro ⟨L, hL, hgen⟩
    let C := AddSubmonoid.closure (L : Set (ℕ × ℕ))
    refine ⟨L, le_antisymm ?_ ?_, L.finite_toSet⟩
    · exact AddSubmonoid.closure_le.mpr (fun x hx => hL x hx)
    · intro x hx
      exact hgen (fun n m => (n,m) ∈ C) C.zero_mem
        (fun _ _ _ _ hu hv => C.add_mem hu hv)
        (fun _ h => AddSubmonoid.subset_closure h) x.1 x.2 hx
  · rintro ⟨S, he, hfin⟩
    have hS : S ⊆ ↑(blockMonoid F hs) := AddSubmonoid.closure_le.mp he.le
    refine ⟨hfin.toFinset, fun _ h => hS (hfin.mem_toFinset.mp h), ?_⟩
    intro H hz hadd hL n m hf
    have hx : (n,m) ∈ AddSubmonoid.closure S := by rw [he]; exact hf
    exact AddSubmonoid.closure_induction (motive := fun x _ => H x.1 x.2)
      (fun x h => hL x (hfin.mem_toFinset.mpr h)) hz
      (fun _ _ _ _ hu hv => hadd _ _ _ _ hu hv) hx

end CriticalBlockStructure
