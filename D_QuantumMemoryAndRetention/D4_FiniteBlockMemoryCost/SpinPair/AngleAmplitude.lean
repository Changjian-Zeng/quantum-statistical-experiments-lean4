import BinomialRatio

noncomputable section
namespace AngleEntropy

def entropy (x : ℝ) := -x * Real.log x - (1-x) * Real.log (1-x)

def bZero (x y : ℝ) := (x*(1-x)/(y*(1-y)))^((1:ℝ)/4)

def bOne (x y : ℝ) := (1/(x*(1-x)) - 1/(y*(1-y)))/24

def amplitude (h x y : ℝ) := bZero x y * Real.exp (bOne x y / h)

variable {h x y : ℝ}

theorem b_zero_pos (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    0 < bZero x y := by
  exact Real.rpow_pos_of_pos (div_pos (mul_pos lx (sub_pos.mpr hx))
    (mul_pos ly (sub_pos.mpr hy))) _

theorem amplitude_pos (h : ℝ) (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    0 < amplitude h x y :=
  mul_pos (b_zero_pos lx hx ly hy) (Real.exp_pos _)

theorem b_zero_log (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    Real.log (bZero x y) = (Real.log (x*(1-x)) - Real.log (y*(1-y)))/4 := by
  have p := mul_pos lx (sub_pos.mpr hx)
  have q := mul_pos ly (sub_pos.mpr hy)
  rw [bZero, Real.log_rpow (div_pos p q), Real.log_div p.ne' q.ne']
  ring

theorem amplitude_log (h : ℝ) (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    Real.log (amplitude h x y) = Real.log (bZero x y) + bOne x y / h := by
  rw [amplitude, Real.log_mul (b_zero_pos lx hx ly hy).ne' (Real.exp_pos _).ne',Real.log_exp]

theorem amplitude_smooth (hh : 0 < h) (lx : 0 < x) (hx : x < 1) (ly : 0 < y) (hy : y < 1) :
    ContDiffAt ℝ ⊤ (fun w : ℝ × ℝ × ℝ => amplitude w.1 w.2.1 w.2.2) (h,x,y) := by
  have a := sub_pos.mpr hx
  have b := sub_pos.mpr hy
  unfold amplitude bZero bOne
  fun_prop (disch := simp only; positivity)

end AngleEntropy