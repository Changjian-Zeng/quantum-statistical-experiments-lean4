import QuantumCommon.TargetFloor

/-! A linear supporting bound for both directed angular gaps. -/
noncomputable section
namespace QuantumCommon
open Real

def targetRoot (s L : ℝ) : ℝ :=
  ((L+1) - √((L+1)^2 - 4*L*s^2)) / 2

variable {c s x y L e γ : ℝ} {h : ℕ}

theorem target_root (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (hL : 0 < L) :
    let e := targetRoot s L
    0 < e ∧ e ≤ s^2 ∧ e ≤ L*s^2 ∧ L*s^2-(L+1)*e+e^2=0 := by
  let D := (L+1)^2 - 4*L*s^2
  have hD : 0 ≤ D := by
    unfold D
    linarith only [sq_nonneg (L-1), mul_nonneg hL.le (sq_pos_of_pos hc).le,
      congrArg (fun t : ℝ => L*t) hu]
  have h₁ : √D < L+1 := (sqrt_lt (by positivity) (by positivity)).mpr (by
    unfold D
    exact sub_lt_self _ (by positivity))
  have h₂ : L+1-2*s^2 ≤ √D := by
    apply le_sqrt_of_sq_le
    unfold D
    linarith only [mul_nonneg (sq_nonneg c) (sq_nonneg s),
      congrArg (fun t : ℝ => s^2*t) hu]
  have h₃ : L+1-2*(L*s^2) ≤ √D := by
    apply le_sqrt_of_sq_le
    unfold D
    linarith only [mul_nonneg (sq_nonneg L) (mul_nonneg (sq_nonneg c) (sq_nonneg s)),
      congrArg (fun t : ℝ => L^2*s^2*t) hu]
  let e := ((L+1) - √D) / 2
  have he : L*s^2-(L+1)*e+e^2=0 := by
    have hd : (√D)^2 = (L+1)^2 - 4*L*s^2 := sq_sqrt hD
    unfold e
    linarith only [hd]
  exact ⟨by change 0 < e; unfold e; linarith only [h₁],
    by change e ≤ s^2; unfold e; linarith only [h₂],
    by change e ≤ L*s^2; unfold e; linarith only [h₃], he⟩

private theorem quadratic_bound {A B M : ℝ} (hA : 0 < A) (hd : M^2 ≤ A*B) (u v : ℝ) :
    2*M*u*v ≤ A*u^2 + B*v^2 := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [sq_nonneg (A*u-M*v), mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

private theorem support_bound {a b : ℝ} (hc : 0 < c)
    (hu : c^2+s^2=1) (ha : 0 < a) (hb : 0 < b) (he : e ≤ a*s^2)
    (hd : 0 ≤ a*b*s^2-(a+b)*e+e^2)
    (hx : 0 ≤ x) (hh : x ≤ h) :
    e*h ≤ a*x + b*(s*√((h:ℝ)-x)-c*√x)^2 := by
  have hA : 0 < a+b*c^2-e := by
    linarith only [he, mul_pos hb (sq_pos_of_pos hc), mul_nonneg ha.le (sq_nonneg c),
      congrArg (fun t : ℝ => a*t) hu]
  have hD : (b*c*s)^2 ≤ (a+b*c^2-e)*(b*s^2-e) := by
    linear_combination hd + b*e*hu
  have hs := quadratic_bound hA hD (√x) (√((h:ℝ)-x))
  have h₁ := sq_sqrt hx
  have h₂ := sq_sqrt (sub_nonneg.mpr hh)
  linear_combination hs + (a-e)*h₁ - e*h₂

private theorem support_direction (hs : 0 < s) (hu : c^2+s^2=1)
    (hx : 0 ≤ x) (he : x ≤ s^2*h) :
    x ≤ h ∧ c*√x ≤ s*√((h:ℝ)-x) := by
  have hh := he.trans (mul_le_of_le_one_left (Nat.cast_nonneg h)
    (by linarith only [hu, sq_nonneg c]))
  refine ⟨hh, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, mul_pow, sq_sqrt hx, sq_sqrt (sub_nonneg.mpr hh)]
  linarith only [he, congrArg (fun t : ℝ => x*t) hu]

theorem target_tangent (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L) (_he : 0 < e)
    (hes : e ≤ s^2) (heL : e ≤ L*s^2) (hd : 0 ≤ L*s^2-(L+1)*e+e^2)
    (hg : 0 < γ) (ht : L*x+y+max L 1*γ^2*h ≤ e*h) :
    x ≤ h ∧ y ≤ h ∧ targetGapReal c s h x y γ ∧ targetGapReal c s h y x γ := by
  have h₀ : 0 < max L 1 := hL.trans_le (le_max_left _ _)
  have hh := mul_nonneg (mul_pos h₀ (sq_pos_of_pos hg)).le (Nat.cast_nonneg (α := ℝ) h)
  have hx' : x ≤ s^2*h := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [ht, hy, hh, mul_le_mul_of_nonneg_right heL (Nat.cast_nonneg h)]
  have hy' : y ≤ s^2*h := by
    linarith only [ht, mul_nonneg hL.le hx, hh, mul_le_mul_of_nonneg_right hes (Nat.cast_nonneg h)]
  obtain ⟨h₁,h₂⟩ := support_direction hs hu hx hx'
  obtain ⟨h₃,h₄⟩ := support_direction hs hu hy hy'
  refine ⟨h₁,h₃,⟨h₂,?_⟩,⟨h₄,?_⟩⟩
  · have hb := support_bound hc hu hL zero_lt_one heL (by simpa using hd) hx h₁
    linarith only [ht,hb,mul_le_mul_of_nonneg_right (le_max_right L 1)
      (by positivity : 0 ≤ γ^2*h)]
  · have hb := support_bound hc hu zero_lt_one hL (by simpa using hes)
      (by simpa [add_comm] using hd) hy h₃
    apply le_of_mul_le_mul_left _ hL
    linarith only [ht,hb,mul_le_mul_of_nonneg_right (le_max_left L 1)
      (by positivity : 0 ≤ γ^2*h)]

end QuantumCommon
