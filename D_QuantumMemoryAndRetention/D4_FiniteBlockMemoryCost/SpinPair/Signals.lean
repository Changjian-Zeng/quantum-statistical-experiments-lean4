import Marginals
noncomputable section
namespace GroupSampling
open Finset Module
open scoped InnerProductSpace
variable {G H I J L : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype L] {k m : ℕ} {p : G → ℝ} {q : H → ℝ}
  (P : Law p k) (Q : Law q m)

def root (s : Sample G k) : ℝ := √(P.mass s)

def signal (s : Sample G k) (i : G) := root P s * bit s i / p i

theorem root_sq (s : Sample G k) : root P s ^ 2 = P.mass s :=
  Real.sq_sqrt (P.positive s)

theorem mean_root : ∑ s, root P s ^ 2 = 1 := by
  simp only [root_sq,P.total]

theorem mean_signal (i : G) (hi : 0 < p i) :
    ∑ s, root P s * signal P s i = 1 := by
  have h (s) : root P s * signal P s i = P.mass s * bit s i / p i := by
    rw [signal,← root_sq,← mul_div_assoc,pow_two,mul_assoc]
  simp_rw [h]
  rw [← sum_div,P.exact_mass,div_self hi.ne']

theorem mean_signal_sq (i : G) (hi : 0 < p i) :
    ∑ s, signal P s i ^ 2 = (p i)⁻¹ := by
  have h (s : Sample G k) : bit s i ^ 2 = bit s i := by
    unfold bit
    split <;> norm_num
  simp only [signal,div_pow,mul_pow,root_sq,h,← sum_div,P.exact_mass]
  field_simp

def amp (α : I → L → ℂ) (g : I → G) (s : Sample G k) (t : Sample H m) (l : L) (i : I) :=
  ((root Q t * signal P s (g i) : ℝ) : ℂ) * α i l

omit [Fintype L] in
theorem amp_zero (α : I → L → ℂ) (g : I → G) (s : Sample G k) (t : Sample H m)
    (l : L) (i : I) (hn : g i ∉ s.val) : amp P Q α g s t l i = 0 := by
  simp [amp,signal,bit,hn]

theorem amp_bound (α : I → L → ℂ) (g : I → G) (i : I) (hi : 0 < p (g i))
    {r : ℝ} (h : ∑ l, ‖α i l‖^2 ≤ r * p (g i)) :
    ∑ s, ∑ t, ∑ l, ‖amp P Q α g s t l i‖ ^ 2 ≤ r := by
  have e (s t l) : ‖amp P Q α g s t l i‖ ^ 2 =
      signal P s (g i) ^ 2 * (root Q t ^ 2 * ‖α i l‖ ^ 2) := by
    rw [amp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
    ring
  simp_rw [e]
  rw [show (∑ s, ∑ t, ∑ l, signal P s (g i) ^ 2 * (root Q t ^ 2 * ‖α i l‖ ^ 2)) =
      (∑ s, signal P s (g i) ^ 2) * ((∑ t, root Q t ^ 2) * ∑ l, ‖α i l‖ ^ 2) by
        simp only [← mul_sum,← sum_mul],mean_signal_sq P _ hi,mean_root,one_mul,
        inv_mul_le_iff₀ hi,mul_comm (p (g i))]
  exact h

theorem amp_cross (α : I → L → ℂ) (β : J → L → ℂ) (g : I → G) (h : J → H)
    (i : I) (j : J) (hi : 0 < p (g i)) (hj : 0 < q (h j)) :
    ∑ s, ∑ t, ∑ l, star (amp P Q α g s t l i) * amp Q P β h t s l j =
    ∑ l, star (α i l) * β j l := by
  have e (s t l) : star (amp P Q α g s t l i) * amp Q P β h t s l j =
      ((root P s * signal P s (g i) : ℝ) : ℂ) *
      (((root Q t * signal Q t (h j) : ℝ) : ℂ) * (star (α i l) * β j l)) := by
    simp only [amp,star_mul,Complex.ofReal_mul,RCLike.star_def,Complex.conj_ofReal]
    ring
  simp_rw [e]
  rw [show (∑ s, ∑ t, ∑ l, ((root P s * signal P s (g i) : ℝ) : ℂ) *
      (((root Q t * signal Q t (h j) : ℝ) : ℂ) * (star (α i l) * β j l))) =
      (∑ s, ((root P s * signal P s (g i) : ℝ) : ℂ)) *
      ((∑ t, ((root Q t * signal Q t (h j) : ℝ) : ℂ)) * ∑ l, star (α i l) * β j l) by
        simp only [← mul_sum,← sum_mul],← Complex.ofReal_sum,← Complex.ofReal_sum,
        mean_signal P _ hi,mean_signal Q _ hj]
  simp

end GroupSampling
