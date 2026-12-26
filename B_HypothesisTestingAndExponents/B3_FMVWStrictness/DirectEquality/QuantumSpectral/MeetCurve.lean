import QuantumSpectral.MeetTwo
import QuantumSpectral.MeetSingle
import QuantumSpectral.MeetWrongOrderStrict
import QuantumSpectral.MeetMidBlock

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

theorem short_tails {r : ℝ} (outside : r ∉ Ioo shortR0 (shortR0 + 3/10 * Real.log 2)) :
    shortOld r = shortNew r ∧ shortNew r = max 0 (r - shortR) := by
  have k : Real.exp (shortNew r)/2 ≤ max (shortCap r 0) (shortCap r 1) := by
    apply short_upper
    intro t ht
    rcases ht.1.eq_or_lt with z|z
    · rw [← z]; exact le_max_left _ _
    rcases ht.2.eq_or_lt with o|o
    · rw [o]; exact le_max_right _ _
    exact le_of_not_gt (fun n => outside ((short_cap_strict_iff r).mp ⟨t,⟨z,o⟩,n⟩))
  have v := short_floor r
  have lim := (family_tight short_source short_states isCompact_singleton
    ((finite_singleton _).insert _).isCompact r).1
  have eq : shortOld r = shortNew r := le_antisymm lim (Real.exp_le_exp.mp
    ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp (k.trans v)))
  refine ⟨eq,?_⟩
  rw [eq] at v
  apply Real.exp_injective
  have a : Real.exp (r - shortR) = Real.exp r * (16/33) := by
    rw [Real.exp_sub,shortR,Real.exp_log (by norm_num)]
    ring
  have e := k.antisymm v
  rw [short_cap_zero,short_cap_one] at e
  rcases le_total 0 (r-shortR) with l|l
  · rw [max_eq_right l,a]
    have b := Real.one_le_exp_iff.mpr l
    rw [a] at b
    rw [max_eq_right (by linarith)] at e
    linarith
  · rw [max_eq_left l,Real.exp_zero]
    have b := Real.exp_le_one_iff.mpr l
    rw [a] at b
    rw [max_eq_left (by linarith)] at e
    linarith

def shortHalf := shortR0 + Real.log 2 / 6

theorem short_half_peak :
    shortOld shortHalf < shortNew shortHalf ∧
    Real.exp (shortNew shortHalf)/2 = shortCap shortHalf (1/2) ∧
    ∀ h : ℝ, h ≠ 1/2 → shortCap shortHalf h < shortCap shortHalf (1/2) := by
  have a : Real.exp (1/2 * Real.log 2) = 2 * Real.exp (-(1/2 * Real.log 2)) := by
    conv_rhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [← Real.exp_add]
    congr 1
    ring
  have b : Real.tanh (1/2 * Real.log 2) = 1/3 := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,a]
    have pos := Real.exp_pos (-(1/2 * Real.log 2))
    field_simp
    ring
  have z : shortSlope shortHalf (1/2) = 0 := by
    rw [shortSlope,shortHalf,b]
    ring
  have u := short_unique_max z
  refine ⟨short_strict ⟨1/2,by constructor <;> norm_num,
    max_lt (u 0 (by norm_num)) (u 1 (by norm_num))⟩,?_,u⟩
  refine le_antisymm (short_upper _ ?_) (short_below _ (by constructor <;> norm_num))
  intro x _
  by_cases k : x=1/2
  · rw [k]
  exact (u x k).le

end QuantumSpectral
