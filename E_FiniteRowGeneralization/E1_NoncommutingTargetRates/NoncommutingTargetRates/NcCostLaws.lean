import NcCostSpan

namespace NoncommutingTargetRates

open Finset Matrix

variable {m : ℕ} {D I O P : Type}
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq P]
variable [Fintype D] [Fintype I] [Fintype O] {M : ℝ}

theorem le_mul_nu {c r : ℝ} {A : Super m D I O}
    (hc : 0 ≤ c) (h : ∀ s, Decomp M A s → r ≤ c * s) : r ≤ c * Nu M A := by
  rcases hc.eq_or_lt with he | hp
  · obtain ⟨s,hs⟩ := decomp_exists M A
    simpa only [← he,zero_mul] using h s hs
  rw [← div_le_iff₀' hp]
  exact le_nu fun s hs => (div_le_iff₀' hp).mpr (h s hs)

theorem nu_add_le (h : 1 ≤ M) (A B : Super m D I O) :
    Nu M (A + B) ≤ Nu M A + Nu M B := by
  apply sub_le_iff_le_add.mp
  apply le_nu
  rintro s ⟨ι,_,c,a,ha,rfl⟩
  rw [sub_le_iff_le_add]
  apply sub_le_iff_le_add'.mp
  apply le_nu
  rintro t ⟨κ,_,d,b,hb,rfl⟩
  rw [sub_le_iff_le_add',← ha,← hb]
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
    nu_le_decomp h (Sum.elim c d) (Sum.elim a b)

theorem nu_smul_le (h : 1 ≤ M) (c : ℂ) (A : Super m D I O) :
    Nu M (c • A) ≤ ‖c‖ * Nu M A := by
  apply le_mul_nu (norm_nonneg c)
  rintro s ⟨ι,_,d,a,ha,rfl⟩
  rw [← ha,Finset.smul_sum,Finset.mul_sum]
  simpa only [norm_mul,smul_smul,mul_assoc] using
    nu_le_decomp h (fun i => c * d i) a

theorem nu_zero (h : 1 ≤ M) : Nu M (0 : Super m D I O) = 0 := by
  exact le_antisymm (by simpa using nu_smul_le h 0 (0 : Super m D I O)) (nu_nonneg h _)

theorem nu_sum_le (h : 1 ≤ M) {ι : Type} (s : Finset ι) (A : ι → Super m D I O) :
    Nu M (∑ i ∈ s, A i) ≤ ∑ i ∈ s, Nu M (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,nu_zero h,le_refl]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (nu_add_le h _ _).trans (add_le_add le_rfl ih)

theorem nu_atom_sum (h : 1 ≤ M) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (a : ι → Atom m D I O) :
    Nu M (∑ i ∈ s, c i • AtomMat (a i)) ≤ ∑ i ∈ s, ‖c i‖ * AtomWeight M (a i) := by
  exact (nu_sum_le h _ _).trans (sum_le_sum fun i _ =>
    (nu_smul_le h _ _).trans (mul_le_mul_of_nonneg_left (nu_atom_le h _) (norm_nonneg _)))

end NoncommutingTargetRates
