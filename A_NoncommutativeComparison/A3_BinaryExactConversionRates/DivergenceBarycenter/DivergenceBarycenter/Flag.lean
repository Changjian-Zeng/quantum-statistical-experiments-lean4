import Mathlib

noncomputable section
open Set Filter Topology MeasureTheory
namespace DivergenceBarycenter

open Real

def H (s : EReal) (p x : ℝ) : ℝ :=
  if s = ⊤ then max 0 x else if s = ⊥ then min 0 x else if s = 0 then p*x
  else log (1-p+p*exp (s.toReal*x)) / s.toReal

def z (s : EReal) (p x : ℝ) : ℝ :=
  (exp (s.toReal*x)-1) / (1-p+p*exp (s.toReal*x))

def w (s : EReal) (p x : ℝ) : ℝ := if s = 0 then x else z s p x / s.toReal

def second (s : EReal) (p x : ℝ) := -(w s p x * z s p x)
def third (s : EReal) (p x : ℝ) := 2 * w s p x * z s p x ^ 2

def middle : Set ℝ := Ioo (1/4) (3/4)
theorem half_mem : (1/2 : ℝ) ∈ middle := by norm_num [middle]

theorem denom {p : ℝ} (hp : p ∈ middle) (y : ℝ) :
    0 < 1-p+p*exp y := by
  obtain ⟨a,b⟩ := hp
  have h : 0 < p := by linarith
  exact add_pos (by linarith) (by positivity)

theorem z_deriv (s : EReal) (x : ℝ) {p : ℝ} (hp : p ∈ middle) :
    HasDerivAt (fun q => z s q x) (-(z s p x)^2) p := by
  have hd := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).add
    ((hasDerivAt_id' p).mul_const (exp (s.toReal*x)))
  convert (hasDerivAt_const p (exp (s.toReal*x)-1)).div hd (denom hp _).ne' using 1
  · rfl
  simp only [z,Pi.add_apply,Pi.sub_apply,div_pow]
  ring

theorem H_deriv (s : EReal) (x : ℝ) {p : ℝ} (hp : p ∈ middle) :
    HasDerivAt (fun q => H s q x) (w s p x) p := by
  by_cases a : s = ⊤
  · simp [a,H,w,hasDerivAt_const]
  by_cases b : s = ⊥
  · simp [b,H,w,hasDerivAt_const]
  by_cases c : s = 0
  · simpa [c,H,w] using (hasDerivAt_id' p).mul_const x
  have hd := ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).add
    ((hasDerivAt_id' p).mul_const (exp (s.toReal*x)))
  simp only [H,w,a,b,c,ite_false,z]
  convert (hd.log (denom hp _).ne').div_const s.toReal using 1
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem w_deriv (s : EReal) (x : ℝ) {p : ℝ} (hp : p ∈ middle) :
    HasDerivAt (fun q => w s q x) (second s p x) p := by
  by_cases h : s = 0
  · simp [h,second,w,z,hasDerivAt_const]
  simp only [second,w,h,ite_false]
  convert (z_deriv s x hp).div_const s.toReal using 1
  ring

theorem second_deriv (s : EReal) (x : ℝ) {p : ℝ} (hp : p ∈ middle) :
    HasDerivAt (fun q => second s q x) (third s p x) p := by
  convert ((w_deriv s x hp).mul (z_deriv s x hp)).neg using 1
  · rfl
  unfold third second
  ring

theorem z_bound (s : EReal) (x : ℝ) {p : ℝ} (hp : p ∈ middle) :
    |z s p x| ≤ 4 := by
  unfold z
  rw [abs_div,abs_of_pos (denom hp _),div_le_iff₀ (denom hp _),abs_le]
  obtain ⟨a,b⟩ := hp
  have h := exp_pos (s.toReal*x)
  constructor <;> nlinarith

theorem w_bound (s : EReal) {x : ℝ} (hx : 0 ≤ x) {p : ℝ} (hp : p ∈ middle) :
    |w s p x| ≤ 4*x := by
  by_cases hs : s = 0
  · simp only [w,hs,ite_true,abs_of_nonneg hx]; linarith
  by_cases ht : s.toReal = 0
  · simp [w,hs,ht,hx]
  simp only [w,hs,ite_false,z,abs_div,abs_of_pos (denom hp _)]
  rw [div_le_iff₀ (abs_pos.mpr ht),div_le_iff₀ (denom hp _)]
  let y := s.toReal*x
  have h := add_one_le_exp y
  have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
  rw [exp_neg, inv_mul_cancel₀ (exp_pos y).ne'] at h'
  have a : 1 ≤ 4 * (1-p+p*exp y) := by
    have := hp.2
    have h₀ : 0 < p := lt_trans (by norm_num : (0:ℝ) < 1/4) hp.1
    linarith [mul_pos h₀ (exp_pos y)]
  have b : exp y ≤ 4 * (1-p+p*exp y) := by
    nlinarith [hp.1,hp.2,exp_pos y]
  have e : 4*x*|s.toReal| = 4*|y| := by rw [abs_mul,abs_of_nonneg hx]; ring
  rw [e,abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg y),neg_le_abs y]
  · nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg y),
      mul_le_mul_of_nonneg_right (le_abs_self y) (exp_pos y).le]

end DivergenceBarycenter
