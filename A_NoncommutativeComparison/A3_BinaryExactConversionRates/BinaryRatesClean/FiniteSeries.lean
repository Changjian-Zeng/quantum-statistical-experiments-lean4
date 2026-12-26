import NewtonData

noncomputable section
namespace SingleSign
open Polynomial

def finiteSeries (d : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (d+1), Polynomial.monomial n (a n)

theorem finite_coeff {d : ℕ} {a : ℕ → ℂ} (hoff : ∀ n, d < n → a n = 0) (n : ℕ) :
    (finiteSeries d a).coeff n = a n := by
  rw [finiteSeries, finsetSum_coeff, Finset.sum_eq_single n]
  · exact coeff_monomial_same _ _
  · intro m _ ne
    exact coeff_monomial_of_ne _ ne.symm
  · intro hn
    rw [Finset.mem_range] at hn
    rw [coeff_monomial_same]
    exact hoff n (by omega)

theorem finite_degree {d : ℕ} {a : ℕ → ℂ} (hoff : ∀ n, d < n → a n = 0) (hd : a d ≠ 0) :
    (finiteSeries d a).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (finite_coeff hoff n).trans (hoff n hn)
  · rwa [finite_coeff hoff]

end SingleSign

#print axioms SingleSign.finiteSeries
#print axioms SingleSign.finite_coeff
#print axioms SingleSign.finite_degree
