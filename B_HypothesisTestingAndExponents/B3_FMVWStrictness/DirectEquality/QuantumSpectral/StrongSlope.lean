import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuantumSpectral

open Set

private theorem midpoint_interval_bound {g : ℝ → ℝ} {x r y : ℝ}
    (hmid : ∀ a b, g ((a+b)/2) ≤ (g a + g b)/2)
    (hbd : BddAbove (g '' Icc x y)) (hr : r ∈ Icc x y) :
    g r ≤ max (g x) (g y) := by
  let M := sSup (g '' Icc x y)
  have top (z : ℝ) (hz : z ∈ Icc x y) : g z ≤ M :=
    le_csSup hbd ⟨z, hz, rfl⟩
  suffices h : M ≤ (max (g x) (g y) + M)/2 by
    linarith only [h, top r hr]
  refine csSup_le ⟨g r, r, hr, rfl⟩ ?_
  rintro _ ⟨z, ⟨hx, hy⟩, rfl⟩
  rcases le_total (2*z) (x+y) with e | e
  · have h := hmid x (2*z-x)
    rw [show (x+(2*z-x))/2 = z by ring] at h
    have ht := top (2*z-x) ⟨by linarith, by linarith⟩
    linarith only [h, ht, le_max_left (g x) (g y)]
  · have h := hmid (2*z-y) y
    rw [show ((2*z-y)+y)/2 = z by ring] at h
    have ht := top (2*z-y) ⟨by linarith, by linarith⟩
    linarith only [h, ht, le_max_right (g x) (g y)]

private theorem ordered_secants {E : ℝ → ℝ} (hm : Monotone E)
    (hmid : ∀ r s : ℝ, E ((r+s)/2) ≤ (E r+E s)/2)
    {x r y : ℝ} (hx : x < r) (hy : r < y) :
    (E r - E x) / (r-x) ≤ (E y - E r) / (y-r) := by
  by_contra! he
  obtain ⟨a, ha, hb⟩ := exists_between he
  have ha0 : 0 ≤ a := (div_nonneg (sub_nonneg.mpr (hm hy.le)) (sub_nonneg.mpr hy.le)).trans ha.le
  let g (t : ℝ) := E t - a*t
  have hbd : BddAbove (g '' Icc x y) := by
    refine ⟨E y - a*x, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub (hm ht.2) (mul_le_mul_of_nonneg_left ht.1 ha0)
  have hg (s t : ℝ) : g ((s+t)/2) ≤ (g s + g t)/2 := by
    dsimp only [g]
    linarith only [hmid s t]
  have h := midpoint_interval_bound hg hbd (show r ∈ Icc x y from ⟨hx.le, hy.le⟩)
  apply (not_lt_of_ge h)
  dsimp only [g]
  exact max_lt (by linarith only [(lt_div_iff₀ (sub_pos.mpr hx)).mp hb])
    (by linarith only [(div_lt_iff₀ (sub_pos.mpr hy)).mp ha])

theorem strong_support {E : ℝ → ℝ}
    (hm : ∀ r s : ℝ, r ≤ s → E r ≤ E s ∧ E s ≤ E r+(s-r))
    (hmid : ∀ r s : ℝ, E ((r+s)/2) ≤ (E r+E s)/2) (r : ℝ) :
    ∃ h ∈ Set.Icc (0 : ℝ) 1, ∀ x, E r + h*(x-r) ≤ E x := by
  let S := {h : ℝ | ∃ x : ℝ, x < r ∧ (E r - E x) / (r-x) = h}
  have hne : S.Nonempty := ⟨_, r-1, by linarith, rfl⟩
  have hu : 1 ∈ upperBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (by linarith only [(hm x r hx.le).2])
  have hb : BddAbove S := ⟨1, hu⟩
  have hl : 0 ≤ sSup S := by
    obtain ⟨_, hx⟩ := hne
    obtain ⟨x, hxr, rfl⟩ := hx
    exact (div_nonneg (sub_nonneg.mpr (hm x r hxr.le).1) (sub_nonneg.mpr hxr.le)).trans
      (le_csSup hb ⟨x, hxr, rfl⟩)
  refine ⟨sSup S, ⟨hl, csSup_le hne hu⟩, fun x => ?_⟩
  rcases lt_trichotomy x r with hx | rfl | hx
  · have h : (E r - E x) / (r-x) ≤ sSup S := le_csSup hb ⟨x, hx, rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr hx)).mp h]
  · simp
  · have h : sSup S ≤ (E x - E r) / (x-r) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ordered_secants (fun {u v} h => (hm u v h).1) hmid hy hx
    linarith only [(le_div_iff₀ (sub_pos.mpr hx)).mp h]

end QuantumSpectral
