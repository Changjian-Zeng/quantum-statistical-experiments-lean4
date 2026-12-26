import AngleCircle
import AngleEntropy

noncomputable section
namespace AngleLocal
open AngleCircle Real ComplexConjugate
open Complex (I)

def leftArg (c s r t : ℝ) : ℂ := (c:ℂ) + s * position r t
def rightArg (c s r t : ℝ) : ℂ := (s:ℂ) - c * position r t

def phase (c s r h i j t : ℝ) : ℂ :=
  ((h-j:ℝ):ℂ) * Complex.log (leftArg c s r t) + (j:ℂ) * Complex.log (rightArg c s r t) -
    (i:ℂ) * ((Real.log r:ℂ) + (t:ℂ)*I)

def density (c s r h i j t : ℝ) := Complex.exp (phase c s r h i j t)

variable {c s r t a : ℝ}

theorem position_re (r t : ℝ) : (position r t).re = r*Real.cos t := by
  simp [position,Complex.mul_re,Complex.exp_ofReal_mul_I_re]

theorem arc_angle (ha : 0 ≤ a) (ht : t ∈ Set.uIcc (-a) a) : |t| ≤ a := by
  rw [Set.uIcc_of_le (neg_le_self ha)] at ht
  exact abs_le.mpr ht

theorem arg_positive (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ht : |t| < π/2) : 0 < (leftArg c s r t).re ∧ 0 < (rightArg c s r t).re := by
  simp only [leftArg,rightArg,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,position_re]
  have p := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  refine ⟨by positivity,sub_pos.mpr ?_⟩
  rw [← mul_assoc]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (mul_pos hc hr).le (Real.cos_le_one t)) gap

theorem branch (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ht : |t| < π/2) : leftArg c s r t ∈ Complex.slitPlane ∧
    rightArg c s r t ∈ Complex.slitPlane := by
  obtain ⟨p,q⟩ := arg_positive hc hs hr gap ht
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl p), Complex.mem_slitPlane_iff.mpr (Or.inl q)⟩

theorem position_neg (r t : ℝ) : position r (-t) = conj (position r t) := by
  simp [position,← Complex.exp_conj]

theorem density_neg (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ht : |t| < π/2) (h i j : ℝ) :
    density c s r h i j (-t) = conj (density c s r h i j t) := by
  have u : leftArg c s r (-t) = conj (leftArg c s r t) := by
    simp [leftArg,position_neg]
  have v : rightArg c s r (-t) = conj (rightArg c s r t) := by
    simp [rightArg,position_neg]
  obtain ⟨p,q⟩ := branch hc hs hr gap ht
  rw [density,density,← Complex.exp_conj,phase,phase,u,v,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi p),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi q)]
  simp

theorem continuous_density (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (gap : c*r < s)
    (ha : 0 ≤ a) (small : a < π/2) (h i j : ℝ) :
    ContinuousOn (density c s r h i j) (Set.uIcc (-a) a) := by
  have p : Continuous (leftArg c s r) := by unfold leftArg position; fun_prop
  have q : Continuous (rightArg c s r) := by unfold rightArg position; fun_prop
  have g t ht := branch hc hs hr gap ((arc_angle ha ht).trans_lt small) (t := t)
  have u := p.continuousOn.clog (fun t ht => (g t ht).1)
  have v := q.continuousOn.clog (fun t ht => (g t ht).2)
  unfold density phase
  fun_prop

end AngleLocal