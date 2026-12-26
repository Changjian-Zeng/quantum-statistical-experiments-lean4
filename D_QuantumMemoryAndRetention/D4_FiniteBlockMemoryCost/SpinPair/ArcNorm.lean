import AngleCircle

noncomputable section
namespace AngleArc
open Real AngleCircle
open Complex (I)
set_option maxHeartbeats 700000

def edge (a b t : ℝ) : ℂ := (a:ℂ) + b * Complex.exp ((t:ℂ)*I)
def bend (a b : ℝ) := a*b/(a+b)^2
def loss (t : ℝ) := 1 - cos t

theorem edge_sq (a b t : ℝ) :
    ‖edge a b t‖^2 = (a+b)^2 - 2*(a*b)*loss t := by
  rw [Complex.sq_norm,edge,Complex.normSq_add, ← Complex.sq_norm,
    ← Complex.sq_norm, Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real, Real.norm_eq_abs,sq_abs,
    Complex.re_ofReal_mul]
  simp only [Complex.conj_re,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,loss]
  ring

theorem edge_estimate {a b : ℝ} (ha : 0 < a+b) (t : ℝ) :
    ‖edge a b t‖ ≤ (a+b) * exp (-(bend a b * loss t)) := by
  have h := Real.add_one_le_exp (-(bend a b * loss t) + -(bend a b * loss t))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [edge_sq,mul_pow,sq (exp _),← Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply le_of_eq
  unfold bend
  field_simp
  ring

theorem wave_unit (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  rw [wave,Complex.norm_exp]
  simp

def curve (c s r : ℝ) (h j : ℕ) : ℝ :=
  ((h-j:ℕ):ℝ) * bend c (s*r) + (j:ℝ) * bend s (-(c*r))

def center (c s r : ℝ) (h j : ℕ) : ℝ := (c+s*r)^(h-j) * (s-c*r)^j

theorem center_pos {c s r : ℝ} (ha : 0 < c+s*r) (hb : 0 < s-c*r) (h j : ℕ) :
    0 < center c s r h j :=
  mul_pos (pow_pos ha _) (pow_pos hb _)

theorem circle_norm {c s r : ℝ} (ha : 0 < c+s*r) (hb : 0 < s-c*r)
    (h i j : ℕ) (t : ℝ) :
    ‖orbit c s r h i j t‖ ≤ center c s r h j * exp (-(curve c s r h j * loss t)) := by
  have u : (c:ℂ) + s * position r t = edge c (s*r) t := by
    simp only [edge,position,Complex.ofReal_mul,mul_assoc]
  have v : (s:ℂ) - c * position r t = edge s (-(c*r)) t := by
    simp only [edge,position,Complex.ofReal_neg, Complex.ofReal_mul,neg_mul,mul_assoc,
      sub_eq_add_neg]
  rw [orbit,norm_mul,wave_unit,mul_one,norm_mul,norm_pow,norm_pow,u,v]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (edge_estimate ha t) (h-j)
  have hb' : 0 < s + -(c*r) := by simpa only [sub_eq_add_neg] using hb
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (edge_estimate hb' t) j
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow (s + _), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_mul_mul_comm, ← Real.exp_add,center,curve, ← sub_eq_add_neg]
  ring_nf

end AngleArc
