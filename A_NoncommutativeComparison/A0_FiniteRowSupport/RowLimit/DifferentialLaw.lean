import RowMask
import TransformMass

noncomputable section
namespace RowDifferential
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real RowMask RowTransform
open PositiveCharacters (Strict)
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {i : T} {D : RowCompare.System X → ℝ}


structure Law (i : T) (D : RowCompare.System X → ℝ) : Prop where
  sum : ∀ A B, D (A+B) = D A + D B
  mul : ∀ A B, D (A*B) = totalMass A i * D B + totalMass B i * D A
  mono : ∀ A B, reaches A B → D A ≤ D B
  scalar : ∀ (a : ℝ) (ha : 0 < a), D (state (weight X a ha)) = 0

def weighted (i : T) (D : RowCompare.System X → ℝ) (A : RowCompare.System X) :=
  D A + totalMass A i

def entry (D : RowCompare.System X → ℝ) (v : Letter X) := D (state (single v))

theorem Law.one (h : Law i D) : D 1 = 0 := h.scalar 1 zero_lt_one

theorem Law.weighted_add (h : Law i D) : RowMask.Additive (weighted i D) := by
  unfold weighted
  refine ⟨by rw [h.one,total_one,Pi.one_apply,zero_add],fun A B => ?_⟩
  rw [h.sum,total_sum,Pi.add_apply]
  ring

theorem Law.weighted_mono (h : Law i D) : Larger (weighted i D) := by
  intro A B e
  have hm : totalMass A i = totalMass B i := by
    revert e
    exact Quotient.inductionOn₂ A B fun _ _ g => mass_eq g i
  unfold weighted
  exact add_le_add (h.mono A B e) hm.le

theorem mass_single (v : Letter X) (i : T) :
    totalMass (state (single v)) i = 1 + v.x i := by
  change ∑ a : Option Unit, a.elim (1 : ℝ) (fun _ => v.x i) = _
  rw [Fintype.sum_option,Fintype.sum_unique]
  rfl

theorem Law.weighted_entry (h : Law i D) (v : Letter X) :
    value (weighted i D) v = entry D v + v.x i := by
  unfold value weighted entry
  rw [h.one,mass_single,total_one,Pi.one_apply]
  ring

theorem Law.total (h : Law i D) (A : ArrayTable X) :
    D (state A) = ∑ a, entry D (atIndex A a) := by
  have e := h.weighted_add.total A
  simp only [h.weighted_entry,Finset.sum_add_distrib] at e
  change D (state A) + totalMass (state A) i =
    (∑ a, entry D (atIndex A a)) + totalMass (state A) i at e
  exact add_right_cancel e

theorem Law.entry_one (h : Law i D) : entry D 1 = 0 := by
  have e := h.weighted_add.value_one
  rw [h.weighted_entry,Letter.one] at e
  linarith

theorem Law.entry_sub (h : Law i D) (v w : Letter X) :
    entry D (v+w) ≤ entry D v + entry D w := by
  have e := h.weighted_add.sub h.weighted_mono v w
  rw [h.weighted_entry,h.weighted_entry,h.weighted_entry,Letter.add] at e
  linarith

theorem Law.entry_mul (h : Law i D) (x y : Letter X) :
    entry D (x*y) = x.x i * entry D y + y.x i * entry D x := by
  have e := h.total (join (single x) (single y))
  change D (state (single x) * state (single y)) =
    ∑ a : Option Unit × Option Unit, entry D (atIndex (join (single x) (single y)) a) at e
  rw [h.mul,mass_single,mass_single,Fintype.sum_prod_type] at e
  simp only [Fintype.sum_option,Fintype.sum_unique] at e
  change (1+x.x i)*entry D y + (1+y.x i)*entry D x =
    entry D (1*1) + entry D (1*y) + (entry D (x*1) + entry D (x*y)) at e
  simp only [Letter.one_mul,Letter.mul_one,h.entry_one] at e
  linarith

theorem Law.constant (h : Law i D) (a : ℝ) (ha : 0 < a)
    (v : Letter X) (hv : ∀ j, v.x j = a) : entry D v = 0 := by
  have e := h.total (weight X a ha)
  change D (state (weight X a ha)) = ∑ _ : Unit, entry D (atIndex (weight X a ha) ()) at e
  rw [h.scalar,Fintype.sum_unique] at e
  have eq : v = atIndex (weight X a ha) () := Letter.ext hv
  exact (congrArg (entry D) eq).trans e.symm

end RowDifferential
