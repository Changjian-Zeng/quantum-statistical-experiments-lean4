import SpectralReturn

noncomputable section
namespace DirectionalReturn
open Real Matrix SpectralReturn QuantumCommon FlagCriteria.Radius LatticeReturn BlockDiagMemory
open scoped Kronecker
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def quarter (a b : Spec I) := eval a b (fun x => exp (x/4))

theorem split (a b : Spec I) (x : ℝ) :
    eval a b (fun t => exp ((x+t)/4)) = exp (x/4) * quarter a b := by
  simp only [quarter,eval,add_div,exp_add,Finset.mul_sum,mul_left_comm]

theorem quarter_join (a b : Spec I) (c d : Spec O) :
    quarter (a.join c) (b.join d) = quarter a b * quarter c d := by
  rw [quarter,eval_join]
  simp_rw [show ∀ z : ℝ, eval a b (fun t => exp ((t+z)/4)) = exp (z/4) * quarter a b from
    fun z => by simp_rw [add_comm _ z]; exact split _ _ _]
  rw [mul_comm]
  unfold quarter eval
  simp only [Finset.sum_mul,mul_assoc]

theorem quarter_power (a b : Spec I) (n : ℕ) :
    quarter (a.power n) (b.power n) = (quarter a b)^n := by
  induction n with
  | zero =>
    simp [quarter,eval,wt_power,show ∀ u v, posn (a.power 0) (b.power 0) u v = 0 by
      intros; simp [posn,Spec.power,QuantumCommon.law]]
  | succ n ih =>
    rw [quarter,eval_succ]
    simp only [split,ih]
    rw [pow_succ']
    simp only [quarter,eval,Finset.sum_mul,mul_assoc]

theorem quarter_pos (a b : Spec I) (h : 0 < mass a b) : 0 < quarter a b := by
  unfold mass at h
  obtain ⟨i,j,hj⟩ : ∃ i j, 0 < wt a b i j := by
    by_contra! hn
    exact h.not_ge (Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => hn i j)))
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg
    (fun _ _ => mul_nonneg (wt_nn _ _ _ _) (exp_pos _).le))
    ⟨i,Finset.mem_univ _,Finset.sum_pos'
      (fun _ _ => mul_nonneg (wt_nn _ _ _ _) (exp_pos _).le)
      ⟨j,Finset.mem_univ _,mul_pos hj (exp_pos _)⟩⟩

theorem diag_value (C : Step) {J : ℝ} (h : C.G (1/2) = J) :
    quarter (diagSpec C 0) (diagSpec C 1) = exp (C.G (1/4) - J) := by
  rw [quarter,diag_chart h,sub_eq_add_neg,exp_add,mul_comm (exp _),Step.G,exp_log (C.Z_pos _)]
  unfold Step.Z
  simp only [one_mul,one_div,inv_mul_eq_div]

end DirectionalReturn
