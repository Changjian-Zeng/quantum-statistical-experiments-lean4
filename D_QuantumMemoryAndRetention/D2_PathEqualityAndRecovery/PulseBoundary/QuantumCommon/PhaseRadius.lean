import QuantumCommon.PhaseModulus

noncomputable section
namespace QuantumCommon
open Real

def phaseGap (c s : ℝ) (h j i : ℕ) : ℝ :=
  (s * √((h:ℝ)-i) - c * √i)^2 - j

def phaseAxis (c s : ℝ) (h j i : ℕ) : ℝ :=
  (h:ℝ)*s^2 - j - (s^2-c^2)*i

def phaseDiscriminant (c s : ℝ) (h j i : ℕ) : ℝ :=
  phaseAxis c s h j i ^ 2 - 4 * (c*s*((h:ℝ)-i)) * (c*s*i)

def phaseRadius (c s : ℝ) (h j i : ℕ) : ℝ :=
  2 * (c*s*i) / (phaseAxis c s h j i + √(phaseDiscriminant c s h j i))

variable {c s : ℝ} {h j i : ℕ}

theorem phase_axis (hi : i < h) :
    phaseAxis c s h j i = phaseGap c s h j i + 2*c*s*√i*√((h:ℝ)-i) := by
  have hd : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  unfold phaseAxis phaseGap
  linear_combination -s^2 * Real.sq_sqrt hd.le - c^2 * Real.sq_sqrt (Nat.cast_nonneg i)

theorem phase_discriminant (hi : i < h) :
    phaseDiscriminant c s h j i =
    phaseGap c s h j i * (phaseGap c s h j i + 4*c*s*√i*√((h:ℝ)-i)) := by
  have hd : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  rw [phaseDiscriminant, phase_axis hi]
  linear_combination 4*(c*s)^2 * (i:ℝ) * Real.sq_sqrt hd.le +
    4*(c*s)^2 * (√((h:ℝ)-i))^2 * Real.sq_sqrt (Nat.cast_nonneg i)

theorem phase_radius (hc : 0 < c) (hs : 0 < s) (h₀ : 0 < i) (hi : i < h)
    (hg : 0 < phaseGap c s h j i) :
    let r := phaseRadius c s h j i
    let D := phaseDiscriminant c s h j i
    let B := phaseAxis c s h j i
    0 < D ∧ 0 < r ∧ r * √((h:ℝ)-i) < √i ∧
    B - 2*(c*s*((h:ℝ)-i))*r = √D ∧
    c*s*((h:ℝ)-i)*r^2 + c*s*i = B*r := by
  intro r D B
  have hd : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  have hd' : 0 < D := by unfold D; rw [phase_discriminant hi]; positivity
  have hb : 0 < B := by unfold B; rw [phase_axis hi]; positivity
  have hn : 0 < B + √D := by positivity
  have hr : 0 < r := div_pos (by positivity) hn
  have h₁ : r * (B + √D) = 2 * (c*s*i) := div_mul_cancel₀ _ hn.ne'
  have h₂ : B - 2*(c*s*((h:ℝ)-i))*r = √D := by
    apply mul_right_cancel₀ hn.ne'
    have hd'' : (√D)^2 = B^2 - 4 * (c*s*((h:ℝ)-i)) * (c*s*i) := Real.sq_sqrt hd'.le
    linear_combination -hd'' - 2*(c*s*((h:ℝ)-i))*h₁
  refine ⟨hd',hr,?_,h₂,?_⟩
  · apply (mul_lt_mul_iff_left₀ hn).mp
    rw [mul_right_comm r, h₁]
    have hm : 2*c*s*√i*√((h:ℝ)-i) < B + √D := by
      unfold B
      rw [phase_axis hi]
      linarith only [hg, Real.sqrt_nonneg D]
    calc
      _ = √i * (2*c*s*√i*√((h:ℝ)-i)) := by
        linear_combination -2*c*s*√((h:ℝ)-i) * Real.sq_sqrt (Nat.cast_nonneg i)
      _ < _ := mul_lt_mul_of_pos_left hm (by positivity)
  · linear_combination -h₁/2 - r*h₂/2

end QuantumCommon
