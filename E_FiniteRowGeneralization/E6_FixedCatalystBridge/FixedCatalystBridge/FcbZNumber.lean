import FcbBase

namespace FixedCatalystBridge

def phaseThird (d : ℂ → ℂ → ℂ := (· / ·)) : ℂ := d (3 + 4 * Complex.I) 5

theorem phaseThird_rat : ∃ a b : ℚ, phaseThird.re = a ∧ phaseThird.im = b := by
  refine ⟨3/5,4/5,?_⟩
  norm_num [phaseThird, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem phaseThird_norm : ‖phaseThird‖ = 1 := by
  have hs : ‖phaseThird‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    norm_num [phaseThird, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  nlinarith [norm_nonneg phaseThird]

theorem phaseThird_residue (n : ℕ) :
    ∃ a b : ℤ, ((3 + 4 * Complex.I) ^ (n + 1)).re = 5 * a + 3 ∧
      ((3 + 4 * Complex.I) ^ (n + 1)).im = 5 * b + 4 := by
  induction n with
  | zero =>
    refine ⟨0,0,?_⟩
    norm_num
  | succ n ih =>
    obtain ⟨a,b,hr,hi⟩ := ih
    refine ⟨3*a - 4*b - 2, 4*a + 3*b + 4, ?_⟩
    rw [pow_succ _ (n.succ), Complex.mul_re, Complex.mul_im, hr, hi]
    norm_num
    constructor <;> ring

theorem phaseThird_not_root (n : ℕ) (hn : 0 < n) : phaseThird ^ n ≠ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro he
  rw [phaseThird, div_pow, div_eq_iff (by norm_num : (5 : ℂ) ^ (k + 1) ≠ 0), one_mul] at he
  obtain ⟨_,b,_,hi⟩ := phaseThird_residue k
  rw [he] at hi
  have him : ((5 : ℂ) ^ (k + 1)).im = 0 := by
    exact_mod_cast Complex.ofReal_im ((5 : ℝ) ^ (k + 1))
  rw [him] at hi
  have hc : (0 : ℤ) = 5 * b + 4 := by exact_mod_cast hi
  omega

end FixedCatalystBridge
