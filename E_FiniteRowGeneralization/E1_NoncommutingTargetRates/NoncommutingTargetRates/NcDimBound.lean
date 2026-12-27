import NcDimLabels

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

variable [Fintype D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {M : ℝ}

theorem dim_super_bound (a : D) (hM : 1 ≤ M) (A : Super m D I O)
    (h : ∀ x y, ‖A x y‖ ≤ 1)
    (hv : ∀ p : Atom m D I O, g < (dimSupport p.1).card → DimCoeff a A p = 0) :
    Nu M A ≤ (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
      DimSeries m g ((Fintype.card D:ℝ)^4 * (2*M)) := by
  have hm := zero_le_one.trans hM
  refine (nu_le hM ⟨Atom m D I O,inferInstance,DimCoeff a A,id,
    dim_decomp a A,rfl⟩).trans ?_
  let u := fun w : Fin m → Letter D =>
    if (dimSupport w).card ≤ g then (2*M)^(dimSupport w).card else 0
  have he (p : Atom m D I O) : ‖DimCoeff a A p‖ * AtomWeight M p ≤ u p.1 := by
    unfold u
    by_cases hh : (dimSupport p.1).card ≤ g
    · rw [ite_eq_left hh,dim_weight,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (dim_transform_norm a p.1 (DimEntry A p.2.1 p.2.2) (fun _ => h _ _)) (pow_nonneg hm _)
    rw [hv p (lt_of_not_ge hh),norm_zero,zero_mul,ite_eq_right hh]
  refine (sum_le_sum (s := univ) (fun p _ => he p)).trans ?_
  calc
    _ = (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 * (∑ w, u w) := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dim_labels a m g (show 0 ≤ 2*M by positivity))
      (by positivity)

scoped notation "DimCd" => (fun (d : ℕ) => 16 * ((d:ℝ) + 1)^8)
scoped notation "DimRate" => (fun (d : ℕ) (M : ℝ) => (d:ℝ)^2 * DimCd d * M)

theorem dim_scale (d : ℕ) {M : ℝ} (hm : 1 ≤ M) :
    (d:ℝ)^4 * (2*M) ≤ DimRate d M := by
  have hw : (d:ℝ)^2 ≤ ((d:ℝ) + 1)^8 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide))
  have h := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 2*(d:ℝ)^2*M by have : 0 ≤ M := zero_le_one.trans hm; positivity)
  dsimp only
  nlinarith only [h,show 0 ≤ 14*(d:ℝ)^2*((d:ℝ)+1)^8*M by
    have : 0 ≤ M := zero_le_one.trans hm; positivity]

theorem dim_scale_one (d : ℕ) (hd : 0 < d) (hM : 1 ≤ M) : 1 ≤ DimRate d M := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine le_trans ?_ (dim_scale d hM)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh)
    (one_le_mul_of_one_le_of_one_le (by norm_num) hM)

theorem dim_super_pair (a : D) (hM : 1 ≤ M) (A : Super m D I O)
    (h : ∀ x y, ‖A x y‖ ≤ 1)
    (hv : ∀ p : Atom m D I O, g+g < (dimSupport p.1).card → DimCoeff a A p = 0) :
    Nu M A ≤ (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
      (DimSeries m g (DimRate (Fintype.card D) M))^2 := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  refine (dim_super_bound a hM A h hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (dim_series_mono _ _ (by positivity) (dim_scale _ hM)).trans
    (dim_series_pair _ _ ((show 0 ≤ (Fintype.card D:ℝ)^4 * (2*M) by positivity).trans
      (dim_scale _ hM)))

end NoncommutingTargetRates
