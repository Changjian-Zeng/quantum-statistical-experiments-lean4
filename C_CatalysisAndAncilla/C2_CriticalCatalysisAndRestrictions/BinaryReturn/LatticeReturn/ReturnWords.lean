import LatticeReturn.ReturnGrid

noncomputable section
namespace LatticeReturn.ReturnGrid
open Real

variable (E : Step) {J : ℝ}

def label (L : ℤ) (i : Fin 2) : ℤ := if i = 0 then L else -L

def scale (L : ℤ) := exp ((L:ℝ)/2) + exp (-((L:ℝ)/2))

abbrev Letter (n : ℕ) := (Fin n → E.I) × Fin 2

def word (t : ℝ) (n : ℕ) (L : ℤ) (x : Letter E n) :=
  (∏ j, E.prob t (x.1 j)) * (exp (t * (label L x.2 : ℝ)) / scale L)

theorem scale_pos (L : ℤ) : 0 < scale L := by unfold scale; positivity

theorem word_pos (t : ℝ) (n : ℕ) (L : ℤ) (x : Letter E n) : 0 < word E t n L x :=
  mul_pos (Finset.prod_pos fun _ _ => E.prob_pos _ _) (div_pos (exp_pos _) (scale_pos _))

theorem word_sum (n : ℕ) (L : ℤ) : ∑ x, word E (1/2) n L x = 1 := by
  rw [Fintype.sum_prod_type]
  have q : ∑ i, exp ((1/2 : ℝ) * (label L i : ℝ)) / scale L = 1 := by
    rw [Fin.sum_univ_two,← add_div]
    simp only [label,ite_true,one_ne_zero,ite_false,Int.cast_neg,one_div,
      inv_mul_eq_div,mul_neg]
    exact div_self (scale_pos L).ne'
  simp only [word,← Finset.mul_sum,q,mul_one]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => E.I) (fun _ i => E.prob (1/2) i)]
  simp [E.prob_sum]

theorem negative_partition : E.G (-(1/2)) = E.G (1/2) := by
  unfold Step.G Step.Z
  rw [← E.symm.sum_comp (fun i => E.p i * exp ((1/2) * (E.l i : ℝ)))]
  simp only [E.symm_p,E.symm_l,Int.cast_neg,mul_neg,neg_mul]

theorem letters_exp (t : ℝ) (ht : E.G t = J) (n : ℕ) (w : Fin n → E.I) :
    (∏ j, E.prob t (w j)) =
      (∏ j, E.p (w j)) * exp (-(n:ℝ)*J + t * (E.value w : ℝ)) := by
  have z : E.Z t = exp J := by rw [← ht,Step.G,exp_log (E.Z_pos _)]
  simp only [Step.prob,z,Finset.prod_div_distrib,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul,
    Step.value,Int.cast_sum,Finset.mul_sum]
  rw [mul_div_assoc,← exp_sub]
  congr 2
  ring

theorem word_exp (t : ℝ) (ht : E.G t = J) (n : ℕ) (L : ℤ) (x : Letter E n) :
    word E t n L x = ((∏ j, E.p (x.1 j)) / scale L) *
      exp (-(n:ℝ)*J + t * ((E.value x.1 : ℝ) + (label L x.2 : ℝ))) := by
  rw [word,letters_exp E t ht,mul_add,← add_assoc,exp_add _ (t * (label L x.2 : ℝ))]
  ring

theorem ratio (h : E.G (1/2) = J) (n : ℕ) (L : ℤ) (x : Letter E n) :
    word E (1/2) n L x =
      exp (((E.value x.1 + label L x.2 : ℤ) : ℝ)) * word E (-(1/2)) n L x := by
  rw [word_exp E _ h,word_exp E _ ((negative_partition E).trans h),
    mul_left_comm (exp _),← exp_add,Int.cast_add]
  congr 2
  ring

theorem chart (n : ℕ) (L : ℤ) : Chart (word E (1/2) n L) (word E (-(1/2)) n L) :=
  fun x => ⟨(word_pos E _ _ _ x).le,_,ratio E rfl n L x⟩

theorem value_bound (top : ∀ i, E.l i ≤ 1) (n : ℕ) (w : Fin n → E.I) :
    E.value w ≤ n := by
  simpa [Step.value] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => top (w i))

theorem outside (top : ∀ i, E.l i ≤ 1) (n : ℕ) {L j : ℤ} (hl : 0 ≤ L)
    (hj : (n:ℤ)+L ≤ j) :
    risk (word E (1/2) n L) (word E (-(1/2)) n L) j = 1 := by
  refine risk_full (word_sum E n L) fun x => ?_
  have le : E.value x.1 + label L x.2 ≤ j := by
    refine (add_le_add (value_bound E top n x.1) ?_).trans hj
    unfold label
    split <;> omega
  rw [ratio E rfl]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by exact_mod_cast le)) (word_pos E _ _ _ x).le

end LatticeReturn.ReturnGrid
