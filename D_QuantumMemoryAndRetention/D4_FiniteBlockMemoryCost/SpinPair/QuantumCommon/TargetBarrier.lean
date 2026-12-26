import QuantumCommon.TargetGrowth
import QuantumCommon.SpinRoot

/-! A uniform growth ratio from the angular gap at the last retained pair. -/
noncomputable section
namespace QuantumCommon
open Real

def targetGap (c s : ℝ) (h k j : ℕ) (γ : ℝ) : Prop :=
  c * √k ≤ s * √((h:ℝ)-k) ∧
    c*s*√k*√((h:ℝ)-k)*γ^2 ≤ ((s*√((h:ℝ)-k)-c*√k)^2-j) * (1+γ)

variable {c s γ : ℝ} {h k j : ℕ}

private theorem gap_algebra {x y H K J : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx' : x^2 = K) (hy' : y^2 = H-K)
    (hg : c*s*x*y*γ^2 ≤ ((s*y-c*x)^2-J)*(1+γ)) :
    let r := (1+γ)*x/y
    c*s*((H-K)*r^2+K) ≤ (H*s^2-J-(s^2-c^2)*K)*r := by
  intro r
  have h₁ : (H-K)*r^2 = (1+γ)^2*K := by
    unfold r
    rw [div_pow, ← hy', mul_div_cancel₀ _ (by positivity : y^2 ≠ 0), mul_pow, hx']
  have h₂ : H*s^2-J-(s^2-c^2)*K = (s*y-c*x)^2-J + 2*c*s*x*y := by
    linear_combination -s^2*hy' - c^2*hx'
  rw [h₁,h₂]
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [mul_assoc _ r, show r*y = (1+γ)*x from div_mul_cancel₀ _ hy.ne', ← hx']
  linarith only [mul_le_mul_of_nonneg_right hg hx.le]

theorem target_gap_scaled (hu : c^2+s^2=1)
    (hk : k ≤ h) (hγ : 0 < γ)
    (hx : c * √k ≤ s * √((h:ℝ)-k))
    (hg : (h:ℝ)*γ^2 ≤ (s*√((h:ℝ)-k)-c*√k)^2-j) :
    targetGap c s h k j γ := by
  have hd : 0 ≤ (h:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
  have h₁ : c*s ≤ 1 := by nlinarith [sq_nonneg (c-s)]
  have h₂ : √k * √((h:ℝ)-k) ≤ h := by
    linarith only [sq_nonneg (√k-√((h:ℝ)-k)), sq_sqrt hd, sq_sqrt (Nat.cast_nonneg k),
      Nat.cast_nonneg (α := ℝ) h]
  have h₃ : c*s*√k*√((h:ℝ)-k) ≤ h := by
    rw [mul_assoc (c*s)]
    exact (mul_le_of_le_one_left (by positivity) h₁).trans h₂
  exact ⟨hx, ((mul_le_mul_of_nonneg_right h₃ (sq_nonneg γ)).trans hg).trans
    (le_mul_of_one_le_right (le_trans (by positivity) hg) (by linarith))⟩

theorem target_gap_barrier (hc : 0 < c) (hs : 0 < s)
    (h₀ : 0 < k) (hk : k ≤ h) (hγ : 0 < γ) (hg : targetGap c s h k j γ) :
    ∃ r, 0 < r ∧ c*r ≤ s ∧ spinBarrier c s h j k r ∧
      (1+γ)^2*k ≤ r^2*((h:ℝ)-k) := by
  obtain ⟨hx,hg⟩ := hg
  have hk' : k < h := by
    refine lt_of_le_of_ne hk ?_
    rintro rfl
    rw [sub_self, sqrt_zero, mul_zero] at hx
    exact (not_lt.mpr hx) (by positivity)
  have hd : 0 < (h:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk')
  let r := (1+γ)*√k / √((h:ℝ)-k)
  have hb : spinBarrier c s h j k r := gap_algebra
    (by positivity : 0 < √k) (sqrt_pos.mpr hd) (sq_sqrt (Nat.cast_nonneg k)) (sq_sqrt hd.le) hg
  have hx' := pow_le_pow_left₀ (mul_nonneg hc.le (sqrt_nonneg _)) hx 2
  rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg k), sq_sqrt hd.le] at hx'
  refine ⟨r, by unfold r; positivity, spin_root_cap hc hs hk' hx' hb, hb, ?_⟩
  unfold r
  rw [div_pow, sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne', mul_pow, sq_sqrt (Nat.cast_nonneg k)]

theorem target_gap_column (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (hk : k ≤ h) (hγ : 0 < γ) (hg : targetGap c s h k j γ) :
    ∑ i ∈ Finset.range (k+1), spinEntry c s h i j ^ 2 ≤
      (1+γ)^2/((1+γ)^2-1) * spinEntry c s h k j ^ 2 := by
  have hv : 1 < 1+γ := by linarith
  by_cases h₀ : k = 0
  · exact target_growth_sum (fun i => spinEntry c s h i j) hv (fun i hi => by omega)
  obtain ⟨r,hr,hw,hb,he⟩ := target_gap_barrier hc hs (Nat.pos_of_ne_zero h₀) hk hγ hg
  exact target_growth_column hc hs hu hj hk hr hw hb hv he

end QuantumCommon
