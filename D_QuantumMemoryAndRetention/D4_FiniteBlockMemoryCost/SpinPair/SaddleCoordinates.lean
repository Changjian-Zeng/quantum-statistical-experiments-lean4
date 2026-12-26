import SaddleCells

noncomputable section
namespace SaddleResponse
open Real AngleContact AngleSaddle Set
set_option maxHeartbeats 1600000

structure Coordinates (c s r H y : ℝ) : Prop where
  inside : Interior c s r
  large : 0 < H
  range : y ∈ Icc (0:ℝ) 1
  below : y < Y c s r

variable {c s r H y δ : ℝ}

def radial (c s r y : ℝ) := r * scale c s r y
def speed (c s r y : ℝ) := √(q c s r * B c s r * (Y c s r-y))

theorem Coordinates.positive (h : Coordinates c s r H y) : 0 < d₂ c s y (radial c s r y) := by
  have a := scale_pos c s r y
  have b := scale_lt_one h.inside h.below
  rw [radial,moved_curvature h.inside a b (stationary h.inside h.below)]
  exact D_pos h.inside a b

def Coordinates.data (h : Coordinates c s r H y) : Data where
  c := c
  s := s
  R := radial c s r y
  H := H
  x := X r
  y := y
  t := (√(H*d₂ c s y (radial c s r y)))⁻¹
  inside := AngleSaddle.inside h.inside (scale_pos _ _ _ _) (scale_lt_one h.inside h.below)
  large := h.large
  range := h.range
  pos := inv_pos.mpr (sqrt_pos.mpr (mul_pos h.large h.positive))
  scale := by
    have u := mul_pos h.large h.positive
    rw [inv_pow,sq_sqrt u.le,mul_inv_cancel₀ u.ne']

theorem Coordinates.near (h : Coordinates c s r H y) (close : Y c s r-y < δ)
    (grow : 1 < δ*(H*(√(Y c s r-y))^3)) : Near δ h.data r :=
  ⟨h.inside,rfl,h.below,rfl,close,grow⟩

theorem Coordinates.loss_bounds (h : Coordinates c s r H y)
    (small : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2)) :
    speed c s r y ≤ h.data.loss ∧ h.data.loss ≤ 3*speed c s r y := by
  have a := scale_pos c s r y
  have b := scale_lt_one h.inside h.below
  have eq : h.data.loss = D c s r (scale c s r y) :=
    h.data.scale_eq.trans (moved_curvature h.inside a b (stationary h.inside h.below))
  rw [eq]
  exact (AngleScale.saddle_bounds h.inside h.below small).2.2

theorem Data.time_identity (p : Data) : p.H*p.loss*p.t^2 = 1 := by
  rw [loss,scale_eq,p.scale]

theorem Data.time_bound (p : Data) {L : ℝ} (hL : 0 < L) (e : L^3 = p.H)
    (low : 1 ≤ L*p.loss) : p.t ≤ 1/L := by
  have h : L^2 ≤ p.H*p.loss := by
    rw [← e,show L^3*p.loss=L^2*(L*p.loss) by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) low
  have j := mul_le_mul_of_nonneg_right h (sq_nonneg p.t)
  rw [← mul_pow,p.time_identity] at j
  rw [le_div_iff₀ hL]
  nlinarith only [j,sq_nonneg (L*p.t-1)]

theorem Data.unit_bound (p : Data) {L : ℝ} (hL : 1 ≤ L) (e : L^3 = p.H)
    (low : 1 ≤ L*p.loss) : 1 ≤ p.H*p.loss^2 := by
  rw [← e,show L^3*p.loss^2=L*(L*p.loss)^2 by ring]
  exact one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ low)

end SaddleResponse

