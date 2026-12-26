import SaddleCompact

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Parameters forward admissible)
set_option maxHeartbeats 1800000

def factor (A ν : ℝ) := √(1+(A^2+1)/ν)

structure Small (U A ν ρ δ E η : ℝ) : Prop where
  positive : 0 < η
  size : η ≤ 1
  lower : η ≤ 1/U
  left : U*η ≤ ρ
  right : U*η < δ
  width : η ≤ δ^2
  step : 4*η*U^2 ≤ δ
  tail : 32*E*U^4*η < min 1 (min (δ^2/2) δ)
  decay : η*factor A ν ≤ δ*(1/U)/2

variable {U A ν ρ δ E η H d ε gap L g S z : ℝ}

theorem small_exists (u : 0 < U) (r : 0 < ρ) (t : 0 < δ) (A ν E : ℝ) :
    ∃ η, Small U A ν ρ δ E η := by
  obtain ⟨x,_,pos,h⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have b := h.const_mul U
  have e := (h.const_mul 4).mul_const (U^2)
  have f := h.const_mul (32*E*U^4)
  have l := h.mul_const (factor A ν)
  simp only [mul_zero,zero_mul] at b e f l
  obtain ⟨n,t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈⟩ :=
    ((h.eventually_lt_const zero_lt_one).and
    ((h.eventually_lt_const (one_div_pos.mpr u)).and
    ((b.eventually_lt_const r).and
    ((b.eventually_lt_const t).and
    ((h.eventually_lt_const (sq_pos_of_pos t)).and
    ((e.eventually_lt_const t).and
    ((f.eventually_lt_const (show 0 < min 1 (min (δ^2/2) δ) by positivity)).and
    (l.eventually_lt_const (show 0 < δ*(1/U)/2 by positivity))))))))).exists
  exact ⟨x n,pos n,t₁.le,t₂.le,t₃.le,t₄,t₅.le,t₆.le,t₇,t₈.le⟩

theorem Small.mono {δ' E' : ℝ} (h : Small U A ν ρ δ E η) (u : 0 < U) (t : 0 < δ)
    (ht : δ ≤ δ') (he : E' ≤ E) : Small U A ν ρ δ' E' η := by
  have a := h.positive
  refine ⟨a,h.size,h.lower,h.left,h.right.trans_le ht,h.width.trans ?_,h.step.trans ht,
    lt_of_le_of_lt ?_ (h.tail.trans_le ?_),h.decay.trans ?_⟩ <;> gcongr

theorem Small.time (h : Small U A ν ρ δ E η) (hu : 1 ≤ U) :
    η < δ := (le_mul_of_one_le_left h.positive.le hu).trans_lt h.right

theorem Small.bound (h : Small U A ν ρ δ E η) (nu : 0 < ν) (hz : 0 ≤ z)
    (g₀ : ν*S ≤ g+η/L^2) (g₁ : g ≤ A^2*z^2) (g₂ : 1/L^2 ≤ z^2) :
    √(1/L^2+S) ≤ factor A ν * z := by
  have u : η/L^2 ≤ z^2 := (div_le_div_of_nonneg_right h.size (sq_nonneg L)).trans g₂
  have b : S ≤ ((A^2+1)/ν)*z^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ nu]
    linarith only [g₀,g₁,u]
  rw [factor,← sqrt_sq hz,← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  linarith only [g₂,b]

theorem Small.rate (h : Small U A ν ρ δ E η) (nu : 0 < ν) (hd : 0 < d) (hz : 0 ≤ z)
    (g₀ : ν*S ≤ g+η/L^2) (g₁ : g ≤ A^2*z^2) (g₂ : 1/L^2 ≤ z^2)
    (cost : gap ≤ η*d*√(1/L^2+S)) : gap ≤ δ*d*((1/U)*z)/2 := by
  have pos := h.positive
  apply cost.trans
  calc
    _ ≤ η*d*(factor A ν*z) := mul_le_mul_of_nonneg_left (h.bound nu hz g₀ g₁ g₂) (by positivity)
    _ = η*factor A ν*(d*z) := by ring
    _ ≤ δ*(1/U)/2*(d*z) := mul_le_mul_of_nonneg_right h.decay (by positivity)
    _ = _ := by ring

structure Size (η L d ε : ℝ) : Prop where
  positive : 0 < L
  high : 2 < η*L
  loss : 1 ≤ d
  step : d ≤ η*L
  width : ε ≤ η

theorem Size.time (h : Size η L d ε) : 1/L < η :=
  (div_lt_iff₀ h.positive).mpr (by linarith only [h.high])

theorem Size.one (h : Size η L d ε) (e : η ≤ 1) : 1 ≤ L :=
  le_trans (by linarith only [h.high] : 1 ≤ η*L) (mul_le_of_le_one_left h.positive.le e)

theorem Small.threshold (h : Small U A ν ρ δ E η) (hu : 1 ≤ U) (ha : U ≤ A)
    (he : 0 < E) (join : 1 < δ*A^3) (s : Size η L d ε) :
    Threshold δ E ε d L (1/U) A := by
  have p := zero_lt_one.trans_le hu
  have b := s.one h.size
  have r := s.positive
  have e := h.positive
  have a := zero_lt_one.trans_le (hu.trans ha)
  have t := e.trans (h.time hu)
  have u : 4*η ≤ δ := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)).trans h.step
  refine ⟨b,s.loss,s.width.trans h.width,by positivity,a,?_,join,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ p,one_mul]
    exact ha
  · calc
      _ ≤ 4*(η*L) := mul_le_mul_of_nonneg_left s.step (by norm_num)
      _ = 4*η*L := by ring
      _ ≤ δ*L := mul_le_mul_of_nonneg_right u r.le
      _ ≤ δ*L^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ b (by decide)) t.le
  have low : 32*E/L < min 1 (min (δ^2/2) δ) := by
    rw [← mul_one_div]
    exact lt_of_le_of_lt (mul_le_mul (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hu)) s.time.le (by positivity) (by positivity)) h.tail
  exact ((div_lt_iff₀ r).mp low).trans_le (mul_le_mul_of_nonneg_left
    (le_self_pow₀ b (by decide)) (by positivity))

end SaddleResponse

