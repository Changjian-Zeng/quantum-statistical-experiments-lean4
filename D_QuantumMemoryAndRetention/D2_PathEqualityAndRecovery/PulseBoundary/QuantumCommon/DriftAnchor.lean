import QuantumCommon.DriftScale

noncomputable section
namespace QuantumCommon
open Real

def driftLipschitz (V ρ L : ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v x y : ℝ, |u-V| ≤ ρ → |v-V| ≤ ρ → |x-V| ≤ ρ → |y-V| ≤ ρ →
    |z u v - z x y| ≤ L*(|u-x|+|v-y|)

variable {n V r ρ L w t : ℝ} {z : ℝ → ℝ → ℝ}

theorem drift_within (hn : 0 < n) (hw : 0 < w) (hρ : 2/w^2 ≤ ρ)
    (ht : n*V-n/w^2-1/4*min (n/w^2) (√(n*w)) ≤ t)
    (ht' : t ≤ n*V-n/w^2) :
    |t/n-V| ≤ ρ := by
  apply le_trans _ hρ
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hn,sub_le_iff_le_add,div_le_iff₀ hn]
  have ha : 0 < n/w^2 := by positivity
  have he : 2 / w^2 * n = 2 * (n/w^2) := by ring
  constructor <;> linarith only [he,ha,ht,ht',min_le_left (n/w^2) (√(n*w))]

theorem drift_anchor (hn : 0 < n) (hw : 0 < w) (hρ : 2/w^2 ≤ ρ)
    (hr : z V V = r) (hz : driftLipschitz V ρ L z) :
    let f := n*V-n/w^2
    |n*z (f/n) (f/n) - n*r| ≤ 2*L*n/w^2 := by
  intro f
  have he : |f/n-V| = 1/w^2 := by
    rw [show f/n-V = -(1/w^2) by unfold f; field_simp; ring,abs_neg,abs_of_pos (by positivity)]
  have h₁ : |f/n-V| ≤ ρ := by
    rw [he]
    exact (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 by norm_num) (sq_nonneg _)).trans hρ
  have h₂ : |V-V| ≤ ρ := by simpa using (abs_nonneg _).trans h₁
  have h := hz _ _ _ _ h₁ h₁ h₂ h₂
  rw [he,hr] at h
  rw [← mul_sub,abs_mul,abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by ring)

theorem drift_motion (hn : 0 < n) (hw : 0 < w) (hρ : 2/w^2 ≤ ρ)
    (hL : 0 ≤ L) (hz : driftLipschitz V ρ L z)
    (ht : n*V-n/w^2-1/4*min (n/w^2) (√(n*w)) ≤ t)
    (ht' : t ≤ n*V-n/w^2) :
    let f := n*V-n/w^2
    |n*z (f/n) (f/n)-n*z (t/n) (f/n)| ≤ L/4*√(n*w) := by
  intro f
  have h₁ := drift_within hn hw hρ ht ht'
  have h₂ : |f/n-V| ≤ ρ := drift_within hn hw hρ
    (sub_le_self _ (by positivity)) le_rfl
  have h := hz _ _ _ _ h₂ h₂ h₁ h₂
  rw [sub_self,abs_zero,add_zero,← sub_div, abs_div,abs_of_pos hn,
    abs_of_nonneg (sub_nonneg.mpr ht')] at h
  rw [← mul_sub,abs_mul,abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left h hn.le).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ hn.ne']
  linarith only [mul_le_mul_of_nonneg_left (show f-t ≤ √(n*w)/4 by
    unfold f; linarith only [ht,min_le_right (n/w^2) (√(n*w))]) hL]

end QuantumCommon
