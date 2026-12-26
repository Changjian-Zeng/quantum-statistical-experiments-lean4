import LatticeReturn.FamilyLaws
import LatticeReturn.FamilyRatio

noncomputable section
namespace LatticeReturn
open Real

namespace Family

variable {B : ℕ} {a : ℝ} (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1)

theorem difference {f : ℝ → ℝ} (hf : ∀ t, cosh ((B:ℝ)*t)-1 = (cosh t-1) * f t)
    (t : ℝ) :
    (spread B a hb ha ha').Z t - base.Z t =
      (a*q B*(cosh t-1)) * (f t-f (1/2)) := by
  have eq : q B * f (1/2) = 1/2 := by
    apply (mul_right_cancel₀ (sub_pos.mpr (one_lt_cosh.mpr (by norm_num : (1:ℝ)/2 ≠ 0))).ne')
    rw [mul_assoc,mul_comm (f _),← hf,q_identity hb]
    ring
  rw [spread_Z,base_Z,hf]
  linear_combination a * (cosh t-1) * eq

theorem contact_from_ratio {f : ℝ → ℝ}
    (hf : ∀ t, cosh ((B:ℝ)*t)-1 = (cosh t-1) * f t) (mono : StrictMonoOn f (Set.Ioi 0))
    {d : ℝ} (hd : 0 < d) (der : HasDerivAt f d (1/2:ℝ))
    (hv : (1-a)/2 + a * (q B * (B:ℝ)^2) < 1/2) :
    Contact (spread B a hb ha ha') base cost := by
  let C := spread B a hb ha ha'
  have hp (t : ℝ) (ht : 0 < t) : 0 < a*q B*(cosh t-1) :=
    mul_pos (mul_pos ha (q_pos hb)) (sub_pos.mpr (one_lt_cosh.mpr ht.ne'))
  have hh : (1:ℝ)/2 ∈ Set.Ioi 0 := by norm_num
  have h := difference hb ha ha' hf
  refine ⟨?_,?_,base_top,spread_top hb ha ha',?_,?_,?_,?_⟩
  · rw [Step.G,spread_center,cost]
  · rw [Step.G,base_center,cost]
  · intro t ht lt
    apply Real.log_lt_log (C.Z_pos _)
    rw [← sub_neg,h]
    exact mul_neg_of_pos_of_neg (hp t ht) (sub_neg.mpr (mono ht hh lt))
  · intro t lt
    have ht : 0 < t := by linarith
    apply Real.log_lt_log (base.Z_pos _)
    rw [← sub_pos,h]
    exact mul_pos (hp t ht) (sub_pos.mpr (mono hh ht lt))
  · have der₁ := (C.Z_deriv (1/2)).sub (base.Z_deriv (1/2))
    have e : C.Z - base.Z = fun t : ℝ =>
        (a*q B*(cosh t-1)) * (f t-f (1/2)) := funext h
    rw [e] at der₁
    have der₂ := (((Real.hasDerivAt_cosh (1/2)).sub_const 1).const_mul (a*q B)).mul
      (der.sub_const (f (1/2)))
    have v := der₁.unique der₂
    simp only [sub_self,mul_zero,zero_add,C,spread_center,base_center] at v
    apply (mul_lt_mul_iff_left₀ (zero_lt_one.trans center_gt)).mp
    rw [← sub_pos,v]
    exact mul_pos (hp _ hh) hd
  rw [spread_var,base_var]
  exact hv

end Family

open Family

theorem contact_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ (C D : Step) (J : ℝ), Contact C D J ∧ 0 < J ∧ J ≤ 1/10 ∧
      log (sqrt (D.variance 0 / C.variance 0)) = J*((k:ℝ)-1/2) := by
  obtain ⟨n,hn,hb,hw⟩ := wide_scale (target_pos k)
  let B := (2:ℕ)^n
  have be : (B:ℝ) = 2^n := by simp [B]
  obtain ⟨f,hf,mono,d,hd,der⟩ := cosh_ratio n hn
  rw [← be] at hb hw hf
  obtain ⟨a,ha,ha',var⟩ := choose_mix hw (target_lt hk)
  refine ⟨spread B a hb ha ha',base,cost,
    contact_from_ratio hb ha ha' hf mono hd der (var.trans_lt (target_lt hk)),cost_pos,cost_small,?_⟩
  rw [base_var,spread_var,var,target_eq]

end LatticeReturn
