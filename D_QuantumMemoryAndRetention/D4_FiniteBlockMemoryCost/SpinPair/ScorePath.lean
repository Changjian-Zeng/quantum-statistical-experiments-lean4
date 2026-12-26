import AngleCubic

noncomputable section
namespace AngleScore
open Real Filter Topology Set AngleLocal AngleCircle

def Z (v : ℝ) : ℂ := -1 + (v:ℂ)*Complex.I
def E (v t : ℝ) := Complex.exp ((t:ℂ)*Z v)
def edge (a b v t : ℝ) := (a:ℂ)+(b:ℂ)*E v t
def path (a b v t : ℝ) := Complex.log (edge a b v t)
def speed (a b v t : ℝ) := ((b:ℂ)*(E v t*Z v))/edge a b v t
def quotient (a b u v : ℝ) := (path a b v u-path a b v 0)/(u:ℂ)

theorem Z_bound (v : ℝ) : ‖Z v‖ ≤ 1+|v| := by
  unfold Z
  apply (norm_add_le _ _).trans_eq
  simp

theorem E_exp (v t : ℝ) :
    E v t = (exp (-t):ℂ)*Complex.exp ((((t*v):ℝ):ℂ)*Complex.I) := by
  rw [E,Complex.ofReal_exp,← Complex.exp_add,Z]
  push_cast
  congr 1
  ring

theorem E_norm (v t : ℝ) : ‖E v t‖ = exp (-t) := by
  rw [E,Complex.norm_exp]
  simp [Z,Complex.mul_re]

theorem E_re (v t : ℝ) : (E v t).re = exp (-t)*cos (t*v) := by
  rw [E_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    zero_mul,sub_zero]

theorem E_zero (v : ℝ) : E v 0 = 1 := by simp [E]

theorem path_zero (a b v : ℝ) : path a b v 0 = Complex.log ((a+b:ℝ):ℂ) := by
  simp [path,edge,E_zero]

theorem edge_lower {t v : ℝ} (ht : 0 ≤ t) (hv : |t*v| < π/2) (a b : ℝ) :
    min a (a+b) ≤ (edge a b v t).re := by
  have p : 0 ≤ (E v t).re := by
    rw [E_re]
    exact (mul_pos (exp_pos _) (cos_pos_of_mem_Ioo (abs_lt.mp hv))).le
  have m : (E v t).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [E_norm]; exact exp_le_one_iff.mpr (by linarith))
  simp only [edge,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rcases le_total 0 b with g|g
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg g p))
  apply (min_le_right _ _).trans
  linarith only [mul_nonpos_of_nonpos_of_nonneg g (sub_nonneg.mpr m)]

theorem path_deriv {a b t v : ℝ} (h : 0 < min a (a+b))
    (ht : 0 ≤ t) (hv : |t*v| < π/2) :
    HasDerivAt (path a b v) (speed a b v t) t := by
  have d : HasDerivAt (fun x : ℝ => (x:ℂ)*Z v) (Z v) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const (Z v))
  have i : edge a b v t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (h.trans_le (edge_lower ht hv a b)))
  have f : HasDerivAt (edge a b v) ((b:ℂ)*(E v t*Z v)) t :=
    (d.cexp.const_mul (b:ℂ)).const_add (a:ℂ)
  exact f.clog_real i

theorem speed_zero (a b v : ℝ) : speed a b v 0 = ((b/(a+b):ℝ):ℂ)*Z v := by
  rw [speed,edge,E_zero,one_mul,mul_one]
  push_cast
  ring

end AngleScore