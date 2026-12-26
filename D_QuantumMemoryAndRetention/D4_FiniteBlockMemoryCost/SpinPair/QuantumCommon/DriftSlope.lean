import QuantumCommon.DriftWindow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace QuantumCommon
open Real

variable {f : ℝ → ℝ} {c R x y μ M : ℝ}

theorem drift_between (hx : |x-c| ≤ R) (hy : |y-c| ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc x y) : |t-c| ≤ R := by
  exact abs_le.mpr ⟨(abs_le.mp hx).1.trans (sub_le_sub_right ht.1 _),
    (sub_le_sub_right ht.2 _).trans (abs_le.mp hy).2⟩

theorem drift_mvt {P : ℝ → Prop}
    (hf : ∀ t, |t-c| ≤ R → ∃ a, HasDerivAt f a t ∧ P a)
    (hx : |x-c| ≤ R) (hy : |y-c| ≤ R) (hxy : x < y) :
    P ((f y-f x)/(y-x)) := by
  have hd (t) (ht : t ∈ Set.Icc x y) : HasDerivAt f (deriv f t) t ∧ P (deriv f t) := by
    obtain ⟨a,ha,hp⟩ := hf t (drift_between hx hy ht)
    rw [ha.deriv]
    exact ⟨ha,hp⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxy
    (fun z hz => (hd z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hd z ⟨hz.1.le,hz.2.le⟩).1)
  exact he ▸ (hd t ⟨ht.1.le,ht.2.le⟩).2

theorem drift_strong (hf : ∀ t, |t-c| ≤ R → ∃ a, HasDerivAt f a t ∧ μ ≤ a)
    (hx : |x-c| ≤ R) (hy : |y-c| ≤ R) (hxy : x ≤ y) :
    μ*(y-x) ≤ f y-f x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp
    (drift_mvt (P := fun a => μ ≤ a) hf hx hy h)

theorem drift_abs_strong (hf : ∀ t, |t-c| ≤ R → ∃ a, HasDerivAt f a t ∧ μ ≤ a)
    (hx : |x-c| ≤ R) (hy : |y-c| ≤ R) : μ*|y-x| ≤ |f y-f x| := by
  rcases le_total x y with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (drift_strong hf hx hy he).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (f y),abs_of_nonneg (sub_nonneg.mpr he)]
    exact (drift_strong hf hy hx he).trans (le_abs_self _)

theorem drift_abs_lip (hf : ∀ t, |t-c| ≤ R → ∃ a, HasDerivAt f a t ∧ |a| ≤ M)
    (hx : |x-c| ≤ R) (hy : |y-c| ≤ R) : |f x-f y| ≤ M*|x-y| := by
  have h (u v : ℝ) (hu : |u-c| ≤ R) (hv : |v-c| ≤ R) (huv : u < v) :
      |f v-f u| ≤ M*|v-u| := by
    have hs := drift_mvt (P := fun a => |a| ≤ M) hf hu hv huv
    rw [abs_div] at hs
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huv.ne'))).mp hs
  rcases lt_trichotomy x y with he|he|he
  · rw [abs_sub_comm,abs_sub_comm x]
    exact h x y hx hy he
  · simp [he]
  · exact h y x hy hx he

end QuantumCommon
