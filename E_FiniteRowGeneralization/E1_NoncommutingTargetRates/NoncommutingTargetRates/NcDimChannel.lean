import NcDimLocal

namespace NoncommutingTargetRates
open Finset Matrix BlockDiagMemory
variable {m g : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M ρ : ℝ}

theorem dim_cp_entry (Φ : CPMap I O) (a b : O) (i j : I) :
    Φ.apply (Matrix.single i j (1:ℂ)) a b =
      ∑ r, Φ.kraus r a i * star (Φ.kraus r b j) := by
  rw [CPMap.apply,Matrix.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem dim_cp_diagonal (Φ : CPMap I O) (i : I) :
    (Φ.krausSum i i).re = ∑ r, ∑ x, ‖Φ.kraus r x i‖^2 := by
  rw [CPMap.krausSum,Matrix.sum_apply,Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem dim_cp_partial (Φ : CPMap I O) (h : ∀ i, (Φ.krausSum i i).re ≤ 1)
    (a : O) (i : I) : (∑ r, ‖Φ.kraus r a i‖^2) ≤ 1 := by
  have hh := h i
  rw [dim_cp_diagonal] at hh
  refine le_trans (sum_le_sum fun r _ => ?_) hh
  exact single_le_sum (f := fun x => ‖Φ.kraus r x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ a)

theorem dim_cp_norm (Φ : CPMap I O) (h : ∀ i, (Φ.krausSum i i).re ≤ 1)
    (a b : O) (i j : I) :
    ‖Φ.apply (Matrix.single i j (1:ℂ)) a b‖ ≤ 1 := by
  rw [dim_cp_entry]
  refine (norm_sum_le _ _).trans ?_
  have hs : (∑ r, ‖Φ.kraus r a i * star (Φ.kraus r b j)‖) ≤
      ∑ r, (‖Φ.kraus r a i‖^2 + ‖Φ.kraus r b j‖^2) / 2 := by
    refine sum_le_sum fun r _ => ?_
    rw [norm_mul,norm_star]
    nlinarith only [sq_nonneg (‖Φ.kraus r a i‖ - ‖Φ.kraus r b j‖)]
  rw [← sum_div,sum_add_distrib] at hs
  linarith only [hs,dim_cp_partial Φ h a i,dim_cp_partial Φ h b j]

scoped notation "DimBody" => (fun {m : ℕ} {D I O : Type}
    (K : Matrix (Space m D O) (Space m D I) ℂ) (o : O) (i : I) =>
  Matrix.of (fun y x => K (y,o) (x,i)))

def KrausDegree (g : ℕ) (Φ : CPMap (Space m D I) (Space m D O)) : Prop :=
  ∀ r o i, DimBody (Φ.kraus r) o i ∈ DimLow m D g

theorem dim_cp_vanish (a : D) (Φ : CPMap (Space m D I) (Space m D O))
    (h : KrausDegree g Φ) (p : Atom m D I O)
    (hp : g+g < (dimSupport p.1).card) :
    DimCoeff a (SuperMat m D I O Φ.toLinearMap) p = 0 := by
  change ∑ z : Fin m → SlotPair D,
    Φ.apply (Matrix.single ((fun j => (z j).2.1),p.2.2.1) ((fun j => (z j).2.2),p.2.2.2) 1)
      ((fun j => (z j).1.1),p.2.1.1) ((fun j => (z j).1.2),p.2.1.2) *
      ∏ j, DimDual a (p.1 j) (z j) = 0
  simp only [dim_cp_entry,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  have hh := dim_low_zero (g := g) a p.1
    (h r p.2.1.1 p.2.2.1) (h r p.2.1.2 p.2.2.2) hp
  simp only [Matrix.of_apply] at hh
  exact hh

end NoncommutingTargetRates
