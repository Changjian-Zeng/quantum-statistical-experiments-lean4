import QuantumSpectral.WordTags
import ZeroInterDuality.SymmetricCompression

/-! The polynomial and squared Frobenius norm of a permutation-invariant
matrix use the same coefficients indexed by joint letter counts. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality

private theorem entry_pair {m : ℕ} (X Y : Space m) :
    (Xᴴ * Y).trace =
      ∑ i : Fin m × Fin m, star (X i.1 i.2) * Y i.1 i.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem sq_letters {m : ℕ} (Z : Space m) :
    sq Z = ∑ i : Fin m × Fin m, ‖Z i.1 i.2‖^2 := by
  rw [sq, entry_pair, Complex.re_sum]
  simp only [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem eq_zero_of_sq {m : ℕ} (X : Space m) (h : sq X = 0) : X = 0 := by
  rw [sq_letters] at h
  ext i j
  have pos (p : Fin m × Fin m) (_ : p ∈ Finset.univ) : 0 ≤ ‖X p.1 p.2‖^2 := sq_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg pos).mp h (i,j) (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem sum_tags {ι R : Type} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {n : ℕ} (f : (ι → Fin (n+1)) → R) :
    (∑ w : Fin n → ι, f (tagOf w)) = ∑ q, (multiplicity n q : R) * f q := by
  calc
    _ = ∑ w : Fin n → ι, ∑ q, if tagOf w = q then f q else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl

theorem prod_letters {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : Fin n → ι) (z : ι → ℂ) :
    (∏ j, z (w j)) = monomialAt n (tagOf w) z := by
  calc
    _ = ∏ j, ∏ i, if w j = i then z i else 1 := by simp
    _ = _ := by
      rw [Finset.prod_comm, monomialAt]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      rfl

private def wordPair (m n : ℕ) :
    (Fin n → Fin m × Fin m) ≃ (Fin (m^n) × Fin (m^n)) where
  toFun w := ((tupleEquivPow m n).symm (fun j => (w j).1),
              (tupleEquivPow m n).symm (fun j => (w j).2))
  invFun p := fun j => (tupleEquivPow m n p.1 j, tupleEquivPow m n p.2 j)
  left_inv w := by funext j; simp
  right_inv p := by simp

private theorem power_letters {m n : ℕ} (Z : Space m) (w : Fin n → Fin m × Fin m) :
    matTensorPow Z n (wordPair m n w).1 (wordPair m n w).2 =
      monomialAt n (tagOf w) (fun i => Z i.1 i.2) := by
  unfold wordPair
  simp only [Equiv.coe_fn_mk, matTensorPow_apply_tuple]
  exact prod_letters w (fun i => Z i.1 i.2)

theorem group_words {m n : ℕ} (X : Space (m^n)) (hx : X ∈ symSubalg m n) :
    ∃ c : ((Fin m × Fin m) → Fin (n+1)) → ℂ,
      (∀ Z : Space m, evalWord n X Z = ∑ q,
        ((multiplicity n q : ℂ) * c q) * monomialAt n q (fun i => Z i.1 i.2)) ∧
      sq X = ∑ q, (multiplicity n q : ℝ) * ‖c q‖^2 := by
  have pick (q : (Fin m × Fin m) → Fin (n+1)) : ∃ a : ℂ,
      ∀ w : Fin n → Fin m × Fin m, tagOf w = q →
        star (X (wordPair m n w).1 (wordPair m n w).2) = a := by
    by_cases hit : ∃ w : Fin n → Fin m × Fin m, tagOf w = q
    · obtain ⟨v, hv⟩ := hit
      refine ⟨star (X (wordPair m n v).1 (wordPair m n v).2), fun w hw => ?_⟩
      have eq : jointType (fun j => (w j).1) (fun j => (w j).2) =
          jointType (fun j => (v j).1) (fun j => (v j).2) := hw.trans hv.symm
      exact congrArg star (symSubalg_eq_of_jointType_eq hx eq)
    · exact ⟨0, fun w hw => (hit ⟨w, hw⟩).elim⟩
  choose c hc using pick
  have coeff (w : Fin n → Fin m × Fin m) := hc (tagOf w) w rfl
  refine ⟨c, ?_, ?_⟩
  · intro Z
    rw [evalWord, entry_pair, ← (wordPair m n).sum_comp]
    simp only [coeff, power_letters, mul_assoc]
    exact sum_tags (fun q => c q * monomialAt n q (fun i => Z i.1 i.2))
  · rw [sq_letters, ← (wordPair m n).sum_comp]
    refine Eq.trans ?_ (sum_tags (fun q => ‖c q‖^2))
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← coeff, norm_star]

end QuantumSpectral
