import SymmetricReturn.Core

noncomputable section
namespace SymmetricReturn.Profile
open Real LatticeReturn LatticeReturn.ReturnGrid AuxiliaryRadius QuantumCommon

variable {m : ℕ} {J : ℝ} (P : Profile m) (E : Step)

def joint (n N : ℕ) (i : Fin 2) : ((Fin N → E.I) × Fin m) → ℝ :=
  attach (QuantumCommon.law (E.prob (level i)) N) (P.rows n i)

theorem joint_nonneg (n N : ℕ) (i : Fin 2) (x : (Fin N → E.I) × Fin m) :
    0 ≤ P.joint E n N i x :=
  mul_nonneg (law_nonneg _ _ (fun k => (E.prob_pos _ k).le) x.1)
    (row_nonneg P.nonneg P.total _ x.2)

theorem joint_sum (n N : ℕ) (i : Fin 2) : ∑ x, P.joint E n N i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,attach,rows,← Finset.mul_sum,row_sum P.nonneg P.total,mul_one]
  exact law_sum _ _ (E.prob_sum _)

theorem row_ratio (n : ℕ) (i : Fin m) :
    P.rows n 0 i = exp (P.shift n i : ℝ) * P.rows n 1 i := by
  have e := row_balance (P.part n) (lattice P.y n i) i
  rw [sub_self,exp_zero,mul_one] at e
  exact e.symm

theorem joint_ratio (n N : ℕ) (x : (Fin N → E.I) × Fin m) :
    P.joint E n N 0 x = exp (((E.value x.1 + P.shift n x.2 : ℤ):ℝ)) * P.joint E n N 1 x := by
  change (∏ j, E.prob (1/2) (x.1 j)) * P.rows n 0 x.2 =
    exp _ * ((∏ j, E.prob (-(1/2)) (x.1 j)) * P.rows n 1 x.2)
  have r : (∏ j, E.prob (1/2) (x.1 j)) =
      exp (E.value x.1 : ℝ) * (∏ j, E.prob (-(1/2)) (x.1 j)) := by
    rw [letters_exp E _ rfl,letters_exp E _ (negative_partition E),mul_left_comm (exp _),
      ← exp_add]
    congr 2
    ring
  rw [r,row_ratio,Int.cast_add,exp_add]
  ring

theorem joint_chart (n N : ℕ) : Chart (P.joint E n N 0) (P.joint E n N 1) :=
  fun x => ⟨P.joint_nonneg E n N 1 x,_,P.joint_ratio E n N x⟩

private theorem tilted_min (a t v : ℝ) :
    min (exp (a+1/2*v)) (exp t * exp (a+-(1/2)*v)) =
      exp (a+t/2) * exp (-|v-t|/2) := by
  rw [← exp_add,← exp_add]
  rcases le_total t v with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le),min_eq_right (exp_le_exp.mpr (by linarith))]
    congr 1
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr le),min_eq_left (exp_le_exp.mpr (by linarith))]
  congr 1
  ring

theorem system_error (h : E.G (1/2) = J) (N : ℕ) (j : ℤ) :
    errorSum (QuantumCommon.law (E.prob (1/2)) N) (QuantumCommon.law (E.prob (-(1/2))) N) j =
      exp (-(N:ℝ)*J+(j:ℝ)/2) * E.W N j := by
  rw [errorSum,Step.W,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hn : 0 ≤ ∏ k, E.p (w k) := Finset.prod_nonneg fun _ _ => (E.pos _).le
  rw [QuantumCommon.law,QuantumCommon.law,letters_exp E _ h,
    letters_exp E _ ((negative_partition E).trans h),mul_left_comm (exp (j:ℝ)),
    ← mul_min_of_nonneg _ _ hn,tilted_min]
  ring

theorem joint_error (h : E.G (1/2) = J) (n N : ℕ) (j : ℤ) :
    risk (P.joint E n N 0) (P.joint E n N 1) j =
      exp (-(N:ℝ)*J+(j:ℝ)/2) / partition P.p (lattice P.y n) * P.sumAt E n N j := by
  let x := QuantumCommon.law (E.prob (1/2)) N
  let y := QuantumCommon.law (E.prob (-(1/2))) N
  refine (threshold P.nonneg P.total (P.part n) x y j).trans ?_
  rw [sumAt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : lattice P.y n i = (P.shift n i : ℝ) := rfl
  unfold x y
  rw [a,← Int.cast_sub,system_error E h,Int.cast_sub,← a,exp_add,← mul_assoc,
    mul_left_comm (row _ _ _),row_half,exp_add]
  ring

theorem sumAt_neg (n N : ℕ) (j : ℤ) : P.sumAt E n N (-j) = P.sumAt E n N j := by
  rw [sumAt,sumAt,← Equiv.sum_comp P.flip]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.weight,P.reflect_shift,show -j - -P.shift n i = -(j-P.shift n i) by ring,
    ReturnGrid.reflect]

end SymmetricReturn.Profile
