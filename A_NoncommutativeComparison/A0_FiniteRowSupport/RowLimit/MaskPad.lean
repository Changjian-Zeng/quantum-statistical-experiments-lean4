import MaskLetter

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}


def splitPad (J : Type) : Option (Option J) ⊕ Unit ≃ Option Unit ⊕ Option J where
  toFun
    | .inl none => .inl none
    | .inl (some none) => .inl (some ())
    | .inl (some (some j)) => .inr (some j)
    | .inr _ => .inr none
  invFun
    | .inl none => .inl none
    | .inl (some _) => .inl (some none)
    | .inr (some j) => .inl (some (some j))
    | .inr none => .inr ()
  left_inv := by rintro ((_ | (_ | j)) | _) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | j)) <;> rfl

theorem split_pad (v : Option J → Letter X) :
    state (padded v) + 1 =
      state (single (v none)) + state (padded (fun j => v (some j))) := by
  change state (stack (padded v) (atom X)) =
    state (stack (single (v none)) (padded (fun j => v (some j))))
  refine relabel_eq (splitPad J) fun _ k => ?_
  change Option (Option J) ⊕ Unit at k
  rcases k with ((_ | (_ | j)) | _) <;> rfl

def atomPad (J : Type) : Option J ≃ Unit ⊕ J where
  toFun
    | none => .inl ()
    | some j => .inr j
  invFun
    | .inl _ => none
    | .inr j => some j
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

theorem at_pad (A : ArrayTable X) :
    state (padded (atIndex A)) = 1 + state A := by
  change state _ = state (stack (atom X) A)
  refine relabel_eq (atomPad A.I) fun _ k => ?_
  cases k <;> rfl


theorem Additive.pad (hf : Additive F) (v : J → Letter X) :
    F (state (padded v)) = F 1 + ∑ a, value F (v a) := by
  revert v
  refine Fintype.induction_empty_option (P := fun K _ => ∀ v : K → Letter X,
    F (state (padded v)) = F 1 + ∑ a, value F (v a)) ?_ ?_ ?_ J
  · intro K L inst e h v
    let := Fintype.ofEquiv L e.symm
    have eq : state (padded (v ∘ e)) = state (padded v) := by
      refine relabel_eq (Equiv.optionCongr e) fun i j => ?_
      cases j <;> rfl
    rw [← eq,h,← e.sum_comp (fun a => value F (v a))]
    rfl
  · intro v
    rw [Fintype.sum_empty,add_zero]
    congr 1
    change state _ = state (atom X)
    refine relabel_eq (Equiv.ofUnique (Option PEmpty) Unit) fun i j => ?_
    cases j with
    | none => rfl
    | some k => exact PEmpty.elim k
  intro K inst h v
  have e := congrArg F (split_pad v)
  rw [hf.sum,hf.sum,h] at e
  rw [Fintype.sum_option]
  unfold value
  unfold value at e
  linarith

theorem Additive.total (hf : Additive F) (A : ArrayTable X) :
    F (state A) = ∑ a, value F (atIndex A a) := by
  have e := hf.pad (atIndex A)
  rw [at_pad,hf.sum] at e
  exact add_left_cancel e

theorem Additive.value_one (hf : Additive F) : value F 1 = 1 := by
  have e := hf.total (atom X)
  change F 1 = ∑ _ : Unit, value F 1 at e
  rw [Fintype.sum_unique] at e
  exact e.symm.trans hf.one

end RowMask
