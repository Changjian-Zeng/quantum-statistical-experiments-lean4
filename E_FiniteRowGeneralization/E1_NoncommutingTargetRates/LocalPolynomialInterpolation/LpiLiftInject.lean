import LpiLiftOrbit

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial

variable {D : Type} {n : ℕ}

variable [Fintype D] [DecidableEq D]

scoped notation "wordRows" => (fun {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (a : ι × ι →₀ ℕ) =>
  univ.filter (fun p : (Fin k → ι) × (Fin k → ι) => pairWord (Prod.fst p) (Prod.snd p) = a))

theorem symbol_coeff_rows (A : Sq (Fin n → D)) (a : D × D →₀ ℕ) :
    AddMonoidAlgebra.coeff (Symbolic A) a = ∑ p ∈ wordRows n a, A p.1 p.2 := by
  classical
  simp only [pair_word_monomial,C_mul_monomial,mul_one,coeff_sum,coeff_monomial,
    Finset.sum_filter,Fintype.sum_prod_type]

theorem word_rows_nonempty {a : D × D →₀ ℕ} (h : a.degree = n) :
    (wordRows n a).Nonempty := by
  obtain ⟨x,y,hx⟩ := pair_word_exists a h
  exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx⟩⟩

theorem symbol_coeff_read {A : Sq (Fin n → D)} (ha : SlotSymm A) (x y : Fin n → D) :
    AddMonoidAlgebra.coeff (Symbolic A) (pairWord x y) =
      ((wordRows n (pairWord x y)).card:ℂ) * A x y := by
  rw [symbol_coeff_rows]
  have h : ∀ p ∈ wordRows n (pairWord x y), A p.1 p.2 = A x y := by
    intro p hp
    obtain ⟨e,he,hf⟩ := pair_word_perm_exists (Finset.mem_filter.mp hp).2
    rw [← he,← hf,ha]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]

theorem symbol_injective {A B : Sq (Fin n → D)} (ha : SlotSymm A) (hb : SlotSymm B)
    (he : Symbolic A = Symbolic B) : A=B := by
  ext x y
  have h : 0 < (wordRows n (pairWord x y)).card :=
    Finset.card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have H := symbol_coeff_read ha x y
  rw [he,symbol_coeff_read hb] at H
  exact (mul_left_cancel₀ (by positivity) H).symm

end LocalPolynomialInterpolation
