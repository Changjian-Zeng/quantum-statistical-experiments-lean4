import QuantumErasure.Coordinates

/-! Root fidelity on finite classical experiments and the erasure obstruction. -/
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sqrt_diag_real (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    CFC.sqrt (diagonal fun i => (x i : ℂ)) = diagonal fun i => (Real.sqrt (x i) : ℂ) := by
  have h : (diagonal fun i => (x i : ℂ)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast hx i
  have hs : (diagonal fun i => (Real.sqrt (x i) : ℂ)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast Real.sqrt_nonneg (x i)
  apply (CFC.sqrt_eq_iff _ _ h.nonneg hs.nonneg).mpr
  rw [diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro i
  exact_mod_cast Real.mul_self_sqrt (hx i)

/-- Root fidelity of two diagonal PSD matrices, including zero entries. -/
theorem fidelity_diag (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    rootFidelity (diagonal fun i => (x i : ℂ)) (diagonal fun i => (y i : ℂ)) =
      ∑ i, Real.sqrt (x i * y i) := by
  unfold rootFidelity
  rw [sqrt_diag_real x hx, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have he (i : ι) : (Real.sqrt (x i) : ℂ) * (y i : ℂ) * (Real.sqrt (x i) : ℂ) =
      ((x i * y i : ℝ) : ℂ) := by
    rw [mul_right_comm]
    exact_mod_cast congrArg (fun a => a * y i) (Real.mul_self_sqrt (hx i))
  simp_rw [he]
  rw [sqrt_diag_real (fun i => x i * y i) (fun i => mul_nonneg (hx i) (hy i))]
  simp [trace_diagonal, Complex.re_sum]

/-- All overlap in the target pair occurs on the failed outcome. -/
theorem fidelity_erasure (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    rootFidelity (diagonal ![1 - (p : ℂ), (p : ℂ), 0])
      (diagonal ![0, (q : ℂ), 1 - (q : ℂ)]) = Real.sqrt (p*q) := by
  have hx : ∀ i, 0 ≤ ![1-p,p,0] i := by
    intro i
    fin_cases i <;> simp [hp, sub_nonneg.mpr hp']
  have hy : ∀ i, 0 ≤ ![0,q,1-q] i := by
    intro i
    fin_cases i <;> simp [hq, sub_nonneg.mpr hq']
  have ex : (fun i : Fin 3 => ((![1-p,p,0] i : ℝ) : ℂ)) = ![1 - (p : ℂ), (p : ℂ), 0] := by
    funext i
    fin_cases i <;> simp
  have ey : (fun i : Fin 3 => ((![0,q,1-q] i : ℝ) : ℂ)) = ![0, (q : ℂ), 1 - (q : ℂ)] := by
    funext i
    fin_cases i <;> simp
  rw [← ex, ← ey, fidelity_diag _ _ hx hy]
  simp [Fin.sum_univ_three]

/-- A common erasure channel forces the product of failure probabilities to
dominate the square of the input root fidelity. -/
theorem fidelity_bound {X Y : Matrix ι ι ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : Converts X Y p q) : (rootFidelity X Y)^2 ≤ p*q := by
  obtain ⟨Φ,hx',hy'⟩ := h
  have ht := rootFidelity_cptp_mono Φ hx.1 hy.1
  rw [hx', hy', fidelity_erasure p q hp hp' hq hq'] at ht
  exact (pow_le_pow_left₀ (rootFidelity_nonneg X Y) ht 2).trans_eq (Real.sq_sqrt (mul_nonneg hp hq))

end QuantumErasure
