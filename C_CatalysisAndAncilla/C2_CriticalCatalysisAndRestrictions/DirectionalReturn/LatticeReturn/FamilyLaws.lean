import LatticeReturn.FamilyScale

noncomputable section
namespace LatticeReturn.Family
open Real

def base : Step where
  I := Fin 3
  p := ![1/4,1/2,1/4]
  l := ![-1,0,1]
  pos := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_three]
  zero := ⟨1,rfl⟩
  one := ⟨2,rfl⟩
  symm := Fin.revPerm
  symm_l := by intro i; fin_cases i <;> norm_num [Fin.revPerm,Fin.rev]
  symm_p := by intro i; fin_cases i <;> rfl

def spread (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1) : Step where
  I := Fin 5
  p := ![a*q B/2,(1-a)/4,(1-a)/2 + a*(1-q B),(1-a)/4,a*q B/2]
  l := ![-(B:ℤ),-1,0,1,B]
  pos := by
    have hp := q_pos hb
    have hq := sub_pos.mpr (q_small hb)
    have h := sub_pos.mpr ha'
    intro i
    fin_cases i <;> simp [ha'] <;> positivity
  total := by simp [Fin.sum_univ_five]; ring
  zero := ⟨2,rfl⟩
  one := ⟨3,rfl⟩
  symm := Fin.revPerm
  symm_l := by intro i; fin_cases i <;> norm_num [Fin.revPerm,Fin.rev]
  symm_p := by intro i; fin_cases i <;> rfl

theorem base_top : ∀ i, base.l i ≤ 1 := by
  change ∀ i : Fin 3, ![-1,0,(1:ℤ)] i ≤ 1
  intro i
  fin_cases i <;> norm_num

theorem base_Z (t : ℝ) : base.Z t = 1 + (cosh t - 1)/2 := by
  rw [Step.Z]
  erw [Fin.sum_univ_three]
  simp [base,cosh_eq]
  ring

theorem base_var : base.variance 0 = 1/2 := by
  simp only [Step.variance,Step.prob_zero,Step.mu_zero]
  erw [Fin.sum_univ_three]
  change (1:ℝ)/4*(((-1:ℤ):ℝ)-0)^2 + 1/2*(((0:ℤ):ℝ)-0)^2 +
    1/4*(((1:ℤ):ℝ)-0)^2 = 1/2
  norm_num

theorem base_center : base.Z (1/2) = center := by
  rw [base_Z,center]
  ring

variable {B : ℕ} {a : ℝ} (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1)

theorem spread_top : ∃ i, 1 < (spread B a hb ha ha').l i := by
  refine ⟨(4 : Fin 5),?_⟩
  change 1 < (B:ℤ)
  exact_mod_cast hb

theorem spread_Z (t : ℝ) :
    (spread B a hb ha ha').Z t =
      1 + (1-a)*(cosh t - 1)/2 + a*q B*(cosh ((B:ℝ)*t)-1) := by
  rw [Step.Z]
  erw [Fin.sum_univ_five]
  simp [spread,cosh_eq,mul_comm t (B:ℝ)]
  ring

theorem spread_var : (spread B a hb ha ha').variance 0 =
    (1-a)/2 + a*(q B*(B:ℝ)^2) := by
  simp only [Step.variance,Step.prob_zero,Step.mu_zero]
  erw [Fin.sum_univ_five]
  simp [spread]
  ring

theorem spread_center : (spread B a hb ha ha').Z (1/2) = center := by
  rw [spread_Z,mul_assoc a (q B),q_identity hb,center]
  ring

end LatticeReturn.Family
