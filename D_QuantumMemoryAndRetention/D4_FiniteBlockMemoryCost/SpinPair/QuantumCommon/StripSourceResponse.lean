import QuantumCommon.StripSourceRegion
import QuantumCommon.StripShift
import QuantumCommon.PhaseShift

noncomputable section
namespace QuantumCommon
open Real

def stripResponse (V C d w : ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, stripZone V w x → stripZone V w y → J x y ≤ C/w^3) ∧
  ∀ x y x' y', stripZone V w x → stripZone V w y →
    stripZone V w x' → stripZone V w y' → x ≤ x' → y ≤ y' →
    d/w*((x'-x)+(y'-y)) ≤ J x y - J x' y' ∧
    J x y - J x' y' ≤ C/w*((x'-x)+(y'-y))

variable {V C d w : ℝ} {J : ℝ → ℝ → ℝ}

theorem strip_response_regular (h : stripResponse V C d w J) :
    stripRegular V C d w J := by
  refine ⟨h.1,?_,fun x y x' y' hx hy hx' hy' hxx hyy =>
    (h.2 x y x' y' hx hy hx' hy' hxx hyy).2⟩
  intro x y x' hx hy hx' hxx
  simpa only [sub_self,add_zero] using (h.2 _ _ _ _ hx' hy hx hy hxx le_rfl).1

private theorem response_upper (hC : 0 < C) (hd : 0 < d) (hw : 0 < w)
    (h : stripResponse V C d w J) {x y X Y : ℝ}
    (hx : stripZone V w x) (hy : stripZone V w y)
    (hX : stripZone V w X) (hY : stripZone V w Y) :
    J x y - J X Y ≤ C/w*(|x-X|+|y-Y|) := by
  have hm : stripZone V w (min x X) := by
    rcases le_total x X with ht|ht
    · rwa [min_eq_left ht]
    · rwa [min_eq_right ht]
  have hn : stripZone V w (min y Y) := by
    rcases le_total y Y with ht|ht
    · rwa [min_eq_left ht]
    · rwa [min_eq_right ht]
  have hl := (h.2 _ _ _ _ hm hn hx hy (min_le_left _ _) (min_le_left _ _)).1
  have hu := (h.2 _ _ _ _ hm hn hX hY (min_le_right _ _) (min_le_right _ _)).2
  have hz : J x y ≤ J (min x X) (min y Y) := sub_nonneg.mp
    ((mul_nonneg (div_pos hd hw).le (add_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_left _ _)))).trans hl)
  have hm' (a b : ℝ) : b-min a b ≤ |a-b| := by
    rcases le_total a b with ht|ht
    · rw [min_eq_left ht,abs_sub_comm]
      exact le_abs_self _
    · rw [min_eq_right ht,sub_self]
      exact abs_nonneg _
  exact (sub_le_sub_right hz _).trans (hu.trans
    (mul_le_mul_of_nonneg_left (add_le_add (hm' x X) (hm' y Y)) (div_pos hC hw).le))

theorem strip_response_abs (hC : 0 < C) (hd : 0 < d) (hw : 0 < w)
    (h : stripResponse V C d w J) {x y X Y : ℝ}
    (hx : stripZone V w x) (hy : stripZone V w y)
    (hX : stripZone V w X) (hY : stripZone V w Y) :
    |J x y - J X Y| ≤ C/w*(|x-X|+|y-Y|) := by
  apply abs_sub_le_iff.mpr
  refine ⟨response_upper hC hd hw h hx hy hX hY,?_⟩
  rw [abs_sub_comm x X,abs_sub_comm y Y]
  exact response_upper hC hd hw h hX hY hx hy

end QuantumCommon
