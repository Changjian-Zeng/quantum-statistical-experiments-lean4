import AngleFace

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O]
  [Fintype J] [DecidableEq J] [Fintype R]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

structure Fit (a : J → ℝ) (X : J → Matrix I I ℂ) (U : J → Matrix O O ℂ)
    (K : J → J → R → Matrix O I ℂ) (d : J → J → R → ℝ) (s : ℝ) : Prop where
  column : ∀ k, ∑ j, a j • ∑ r, exp (s*d j k r) •
    (K j k r * X j * (K j k r)ᴴ) = a k • U k
  endpoint : s = 0 → ∑ j, a j * ∑ k, ∑ r, d j k r *
    (K j k r * X j * (K j k r)ᴴ).trace.re = 0

omit [DecidableEq J] in
theorem fit_of_row {a : J → ℝ} {X : J → Matrix I I ℂ} {U : J → Matrix O O ℂ}
    {K : J → J → R → Matrix O I ℂ}
    (h : Row a X U K) (p : ∀ j, 0 < a j)
    (w u : J → ℝ) (t : ℝ)
    (e : ∀ j k, exp (t*(u k-u j)) * w j = w k/a k * a j)
    (z : t = 0 → ∀ j, w j = a j) :
    Fit w X U K (fun j k _ => u k-u j) t := by
  constructor
  · intro k
    have f (j : J) :
        w j • (∑ r, exp (t*(u k-u j)) • (K j k r * X j * (K j k r)ᴴ)) =
          (w k / a k) • (a j • applyFamily (K j k) (X j)) := by
      rw [← Finset.smul_sum,smul_smul,mul_comm (w j),e,smul_smul]
      rfl
    simp only [f]
    rw [← Finset.smul_sum,h.act k,smul_smul,div_mul_cancel₀ _ (p k).ne']
  intro ht
  let f := flux a X K
  have m (j k : J) : a j * (∑ r, (u k-u j) * (K j k r * X j * (K j k r)ᴴ).trace.re) =
      (u k-u j) * (f j k).trace.re := by
    simp only [f,flux,applyFamily,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
      trace_sum,Complex.re_sum,← Finset.mul_sum]
    ring
  simp only [z ht,Finset.mul_sum]
  have t' : ∑ j, ∑ k, (u k-u j) * (f j k).trace.re = 0 := by
    unfold f
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h.rows]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.cols,sub_self]
  simp only [Finset.mul_sum] at m
  simpa only [m] using t'

namespace Table
variable (p : Table X Y U V)

def coord (j : p.J) := log (p.b j/p.a j)
def mass (s : ℝ) := ∑ j, p.a j * exp (s*p.coord j)
def weight (s : ℝ) (j : p.J) := p.a j * exp (s*p.coord j)/p.mass s

theorem pair (j : p.J) : p.b j = p.a j * exp (p.coord j) := by
  rw [coord,exp_log (div_pos (p.hb j) (p.ha j)),mul_div_cancel₀ _ (p.ha j).ne']

theorem mass_pos (s : ℝ) : 0 < p.mass s := by
  have ne : (Finset.univ : Finset p.J).Nonempty := by
    by_contra h
    have k := p.ma
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at k
    exact zero_ne_one k
  exact Finset.sum_pos (fun j _ => mul_pos (p.ha j) (exp_pos _)) ne

theorem weight_pos (s : ℝ) (j : p.J) : 0 < p.weight s j :=
  div_pos (mul_pos (p.ha j) (exp_pos _)) (p.mass_pos s)

theorem weight_sum (s : ℝ) : ∑ j, p.weight s j = 1 := by
  simp only [weight,← Finset.sum_div]
  exact div_self (p.mass_pos s).ne'

def move (j k : p.J) (_ : p.R) := p.coord k-p.coord j

theorem left_fit (s : ℝ) : Fit (p.weight s) (input X p.u) (output U p.u) p.K p.move s := by
  refine fit_of_row p.left p.ha _ p.coord _ ?_ ?_
  · intro j k
    have a := (p.ha k).ne'
    rw [weight,weight,mul_sub,exp_sub]
    field_simp
  rintro rfl j
  simp [weight,mass,p.ma]

theorem right_fit (s : ℝ) :
    Fit (p.weight s) (input Y p.v) (output V p.v) p.K p.move (s-1) := by
  refine fit_of_row p.right p.hb _ p.coord _ ?_ ?_
  · intro j k
    have a := (p.ha k).ne'
    rw [p.pair k,p.pair j,weight,weight,sub_mul,mul_sub,one_mul,exp_sub,exp_sub,exp_sub]
    field_simp
  intro e j
  rw [sub_eq_zero.mp e]
  simp [weight,mass,← p.pair,p.mb]

end Table
end FlagAngles
