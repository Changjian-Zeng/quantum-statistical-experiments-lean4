import SmallGerm
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A B : Mat m} {X : Mat 3} {b : Fin 3 → ℝ}

theorem ternary_diagonal (p : Support A B X b) (σ : Equiv.Perm (Fin 3)) (j : ℕ) :
    (twist ((normalized X b).submatrix σ σ) (fun i => (b (σ i) : ℂ)) j).charpoly =
      (diagonal (fun i => (b (σ i) : ℂ)^j * (atoms p j (σ i) : ℂ))).charpoly := by
  have h : twist ((normalized X b).submatrix σ σ) (fun i => (b (σ i) : ℂ)) j =
      reindex σ.symm σ.symm (twist (normalized X b) (fun i => (b i : ℂ)) j) := by
    ext i l
    simp [twist,diagonal_mul,reindex_apply]
  rw [h,charpoly_reindex,spectral_diagonal p j,charpoly_diagonal,charpoly_diagonal]
  exact (Equiv.prod_comp σ _).symm

theorem ternary_data (p : Support A B X b) (σ : Equiv.Perm (Fin 3)) (j : ℕ) :
    let Z := (normalized X b).submatrix σ σ
    let U := fun i => b (σ i) ^ j
    let x := fun i => atoms p j (σ i)
    U 0*x 0 + U 1*x 1 + U 2*x 2 = U 0*(Z 0 0).re + U 1*(Z 1 1).re + U 2*(Z 2 2).re ∧
    U 0*x 0*(U 1*x 1) + U 1*x 1*(U 2*x 2) + U 2*x 2*(U 0*x 0) =
      U 0*U 1*(corner Z 0 1).re + U 1*U 2*(corner Z 1 2).re + U 2*U 0*(corner Z 2 0).re ∧
    x 0*x 1*x 2 = Z.det.re := by
  have h := ternary_diagonal p σ j
  refine ⟨?_,?_,?_⟩
  · have m := congrArg Complex.re (trace_match h).symm
    simpa only [trace_fin_three,twist,diagonal_mul,diagonal_apply_eq,Complex.add_re,
      ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re] using m
  · have m := congrArg Complex.re (second_match h).symm
    rw [twist_second] at m
    simp only [second,corner,diagonal_apply,show (0 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide,show (2 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 2 by decide,↓reduceIte,mul_zero,sub_zero,mul_pow,
      Complex.add_re,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_ofReal_mul,
      Complex.ofReal_re] at m
    exact m
  · have d := det_match h
    rw [twist,det_mul,det_diagonal,det_diagonal,Finset.prod_mul_distrib] at d
    have nz : ∏ i, (b (σ i) : ℂ)^j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (p.positive _).ne')
    rw [mul_left_cancel₀ nz d,← Complex.ofReal_prod, Complex.ofReal_re, Fin.prod_univ_three]

end SpectralPairs