import AnchorCharacterLine

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y z : A} {t r : ℝ}

theorem bracket_anchor (s : ScalarShift ν K e u) (hx : Brackets ν K u x) :
    ν x = 1 := by
  obtain ⟨a,_,⟨v,_,p⟩,_⟩ := hx
  have h : ν v.val = 0 := v.property
  rw [p,map_sub,s.anchor,sub_eq_zero] at h
  exact h

theorem bracket_anchor_pos (s : ScalarShift ν K e u)
    (bz : ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z)) : 0 < ν z := by
  obtain ⟨c,hc,p⟩ := bz
  have a := bracket_anchor s p
  rw [map_smul,smul_eq_mul] at a
  exact pos_of_mul_pos_right (zero_lt_one.trans_eq a.symm) hc.le

end AnchorRates
#print axioms AnchorRates.bracket_anchor
#print axioms AnchorRates.bracket_anchor_pos