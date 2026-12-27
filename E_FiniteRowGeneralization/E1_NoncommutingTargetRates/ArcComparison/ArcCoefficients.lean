import RootUnique

/-! Elementary symmetric sums of real columns, with repetitions retained. -/
noncomputable section
namespace ArcFamily
open Polynomial

variable {D : Type} [Fintype D]

def symmetric (x : D → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ s : {s : Finset D // s.card = n}, ∏ i ∈ s.val, x i

theorem symmetric_continuous (D : Type) [Fintype D] (n : ℕ) :
    Continuous (fun x : D → ℝ => symmetric x n) := by
  classical
  unfold symmetric
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => continuous_apply i

theorem symmetric_coeff (x : D → ℝ) (n : ℕ) :
    (∏ i, (1 + C (x i : ℂ) * X)).coeff n = (symmetric x n : ℂ) := by
  classical
  have h (s : Finset D) : (∏ i ∈ s, C (x i : ℂ) * X).coeff n =
      if s.card = n then ((∏ i ∈ s, x i : ℝ) : ℂ) else (0 : ℂ) := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, coeff_C_mul_X_pow,
      Complex.ofReal_prod]
    simp only [eq_comm]
  rw [Finset.prod_one_add, finsetSum_coeff]
  simp only [h, ← Finset.sum_filter]
  unfold symmetric
  rw [Complex.ofReal_sum]
  exact Finset.sum_subtype _ (fun s => by simp) (fun s => ((∏ i ∈ s, x i : ℝ) : ℂ))

theorem symmetric_reindex {E : Type} [Fintype E] (e : E ≃ D) (x : D → ℝ) (n : ℕ) :
    symmetric (fun i => x (e i)) n = symmetric x n := by
  apply Complex.ofReal_injective
  rw [← symmetric_coeff, ← symmetric_coeff, e.prod_comp (fun i => 1 + C (x i : ℂ) * X)]

theorem symmetric_pos {x : D → ℝ} (nn : ∀ i, 0 ≤ x i) (p : 0 < symmetric x (Fintype.card D))
    (i : D) : 0 < x i := by
  classical
  by_contra! h
  have e := le_antisymm h (nn i)
  apply p.ne'
  unfold symmetric
  apply Finset.sum_eq_zero
  intro s _
  have a := Finset.eq_univ_of_card s.val s.property
  apply Finset.prod_eq_zero _ e
  rw [a]
  exact Finset.mem_univ _

theorem ordered_le {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (e : Fin n ≃ Fin n) (he : ∀ i, x i = y (e i)) (i : Fin n) : x i ≤ y i := by
  by_contra! bad
  have small (j : Fin n) (hj : j ∈ Finset.Iic i) : e j ∈ Finset.Iio i := by
    rw [Finset.mem_Iio]
    by_contra! le
    exact bad.not_ge ((hx (Finset.mem_Iic.mp hj)).trans ((he j).trans_le (hy le)))
  have z := Finset.card_le_card_of_injOn e small e.injective.injOn
  rw [Fin.card_Iic, Fin.card_Iio] at z
  omega

theorem ordered_unique {n : ℕ} {x y : Fin n → ℝ} (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (hx : Antitone x) (hy : Antitone y) (h : ∀ k, symmetric x k = symmetric y k) : x = y := by
  obtain ⟨e, he⟩ := SingleSign.parameters_unique px py (by
    ext k
    rw [symmetric_coeff, symmetric_coeff, h])
  exact funext fun i => le_antisymm (ordered_le hx hy e he i)
    (ordered_le hy hx e.symm (fun j => by rw [he, e.apply_symm_apply]) i)

end ArcFamily
