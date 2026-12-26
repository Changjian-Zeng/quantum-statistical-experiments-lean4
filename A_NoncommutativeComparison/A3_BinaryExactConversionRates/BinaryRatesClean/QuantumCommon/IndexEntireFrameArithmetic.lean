import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Separation of two conjugate Gaussian rational numbers at every positive power. -/
namespace QuantumCommon

/-- The substitutions of the imaginary unit by 2 and by -2 modulo 5
separate the Gaussian integer and its conjugate. -/
theorem index_orientation_integer (n : ℕ) :
    ∃ a b u v : ℤ, a + 2 * b = 5 * u ∧ a - 2 * b = 1 + 5 * v ∧
      (8 + Complex.I) ^ (n+1) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      (8 - Complex.I) ^ (n+1) = (a : ℂ) - (b : ℂ) * Complex.I := by
  induction n with
  | zero =>
    refine ⟨8,1,2,1,?_,?_,?_,?_⟩ <;> norm_num
  | succ n ih =>
    obtain ⟨a,b,u,v,_,hv,ha,hb⟩ := ih
    refine ⟨8*a-b,a+8*b,2*a+3*b,v+a-3*b,by ring,by omega,?_,?_⟩
    · rw [pow_succ,ha]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [pow_succ,hb]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring

theorem index_orientation_distinct {n : ℕ} (hn : 0 < n) :
    ((8 + Complex.I) / 32) ^ n ≠ ((8 - Complex.I) / 32) ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,b,u,v,h₁,h₂,ha,hb⟩ := index_orientation_integer k
  rw [ne_eq, div_pow, div_pow, div_left_inj₀ (by norm_num : (32:ℂ) ^ (k+1) ≠ 0), ha, hb]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.sub_im, Complex.intCast_im, Complex.mul_I_im,
    Complex.intCast_re, zero_add, zero_sub] at him
  have hzero : b = -b := by exact_mod_cast him
  omega

end QuantumCommon
