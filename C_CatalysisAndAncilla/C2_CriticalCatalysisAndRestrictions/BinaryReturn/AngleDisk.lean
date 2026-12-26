import AngleCharacter
import AngleEstimate

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

structure Disk where
  val : ℂ
  nz : val ≠ 0
  small : ‖val‖ ≤ 1

namespace Disk

@[ext] theorem ext {x y : Disk} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : CommMonoid Disk where
  one := ⟨1,one_ne_zero,(norm_one).le⟩
  mul x y := ⟨x.val*y.val,mul_ne_zero x.nz y.nz,by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) y.small).trans x.small⟩
  mul_one x := ext (mul_one _)
  one_mul x := ext (one_mul _)
  mul_assoc x y z := ext (mul_assoc _ _ _)
  mul_comm x y := ext (mul_comm _ _)

@[simp] theorem one_val : (1 : Disk).val = 1 := rfl
@[simp] theorem mul_val (x y : Disk) : (x*y).val = x.val * y.val := rfl

def radial (x : ℝ) (p : 0 ≤ x) : Disk :=
  ⟨exp (-x),Complex.ofReal_ne_zero.mpr (exp_pos _).ne',by
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr p)⟩

theorem type_of_character (f : Disk → ℝ) (unit : f 1 = 1)
    (pos : ∀ x, 0 ≤ f x) (add : ∀ x y, f (x*y) = f x * f y)
    (bd : ∃ M, ∀ x, f x ≤ M) :
    ∃ β : Option ℝ, ∀ x, f x = character β ‖x.val‖ := by
  obtain ⟨M,b⟩ := bd
  have small (x : Disk) : f x ≤ 1 := by
    by_contra! a
    obtain ⟨n,e⟩ := pow_unbounded_of_one_lt M a
    have k (i : ℕ) : f (x^i) = f x ^ i := by
      induction i with
      | zero => rw [pow_zero,unit,pow_zero]
      | succ i ih => rw [pow_succ,add,ih,pow_succ]
    rw [← k] at e
    exact e.not_ge (b _)
  have phase (x : Disk) (p : ‖x.val‖ = 1) : f x = 1 := by
    let y : Disk := ⟨x.val⁻¹,inv_ne_zero x.nz,by rw [norm_inv,p,inv_one]⟩
    have e : x*y = 1 := ext (mul_inv_cancel₀ x.nz)
    have a := mul_le_of_le_one_right (pos x) (small y)
    rw [← add,e,unit] at a
    exact (small x).antisymm a
  let d := fun x : ℝ => radial (max x 0) (le_max_right _ _)
  have de (x : ℝ) (a : 0 ≤ x) : (d x).val = (exp (-x) : ℂ) := by
    simp [d,radial,max_eq_left a]
  have c : Character (fun x => f (d x)) := by
    refine ⟨?_,fun _ _ => pos _,?_,⟨M,fun _ _ => b _⟩⟩
    · have e : d 0 = 1 := ext (by rw [de _ le_rfl,neg_zero,exp_zero,Complex.ofReal_one,one_val])
      exact (congrArg f e).trans unit
    intro x y u v
    exact (congrArg f (show d (x+y) = d x*d y from ext (by
      rw [mul_val,de _ u,de _ v,de _ (add_nonneg u v),neg_add,exp_add,Complex.ofReal_mul]))).trans
        (add _ _)
  obtain ⟨β,t⟩ : ∃ β : Option ℝ, ∀ x : ℝ, 0 ≤ x → f (d x) = character β (exp (-x)) := by
    rcases c.classify with h|⟨a,_,h⟩
    · refine ⟨none,?_⟩
      intro x p
      rcases p.eq_or_lt with e|e
      · subst x
        simpa [character] using c.unit
      simp [h x e,character,(exp_lt_one_iff.mpr (neg_lt_zero.mpr e)).ne]
    exact ⟨some a,fun x p => (h x p).trans (exp_mul _ _)⟩
  refine ⟨β,fun x => ?_⟩
  have u := norm_pos_iff.mpr x.nz
  have v := neg_nonneg.mpr (Real.log_nonpos u.le x.small)
  let y : Disk := ⟨x.val / ‖x.val‖,div_ne_zero x.nz (Complex.ofReal_ne_zero.mpr u.ne'),by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,div_self u.ne']⟩
  have k : ‖y.val‖ = 1 := by
    change ‖x.val / (‖x.val‖:ℂ)‖ = 1
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,div_self u.ne']
  have z : x = y * d (-log ‖x.val‖) := ext (by
    rw [mul_val,de _ v,neg_neg,exp_log u]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr u.ne')).symm)
  exact (congrArg f z).trans (by
    rw [add,phase y k,one_mul,t _ v,neg_neg,exp_log u])

end Disk
end AngleExtension
