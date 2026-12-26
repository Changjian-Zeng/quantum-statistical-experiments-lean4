import QuantumCommon.PairedBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- The same complex parameter is used by the two factors. -/
def arcValue (p : ℝ) (z : ℂ) := Complex.exp ((Real.log p : ℂ) * z)

theorem arcValue_pair {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (he : (p:ℂ) * q = (r:ℂ) * s) (z : ℂ) :
    arcValue p z * arcValue q z = arcValue r z * arcValue s z := by
  have hh : p*q = r*s := Complex.ofReal_injective (by simpa using he)
  have h := congrArg Real.log hh
  rw [Real.log_mul hp.ne' hq.ne',Real.log_mul hr.ne' hs.ne'] at h
  unfold arcValue
  rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_add,h]

def arcPath {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosDef) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  V * diagonal (fun i => arcValue (h.isHermitian.eigenvalues i) z) * Vᴴ

set_option maxRecDepth 5000 in
theorem arcPath_zero (h : E.PosDef) : arcPath h 0 = 1 := by
  have he (i) : arcValue (h.isHermitian.eigenvalues i) 0 = 1 := by simp [arcValue]
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  have hh : V * Vᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have hd : diagonal (fun i => arcValue (h.isHermitian.eigenvalues i) 0) = 1 := by
    ext i j
    rw [diagonal_apply,Matrix.one_apply,he]
  simpa only [arcPath,hd,Matrix.mul_one] using hh

theorem arcPath_one (h : E.PosDef) : arcPath h 1 = E := by
  have he (i) : arcValue (h.isHermitian.eigenvalues i) 1 = (h.isHermitian.eigenvalues i : ℂ) := by
    simp only [arcValue,mul_one, ← Complex.ofReal_exp,Real.exp_log (h.eigenvalues_pos i)]
  simp only [arcPath,he]
  exact h.isHermitian.spectral_theorem.symm

theorem arc_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (p q : ι → ℂ) (h : A * diagonal p = diagonal p * A)
    (hq : ∀ i j, p i = p j → q i = q j) : A * diagonal q = diagonal q * A := by
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm (q i)]
  by_cases he : A i j = 0
  · simp [he]
  have hh := congrArg (fun M => M i j) h
  rw [mul_diagonal,diagonal_mul,mul_comm (p i)] at hh
  rw [hq j i (mul_left_cancel₀ he hh)]

theorem arc_conjugate {ι : Type} [Fintype ι] [DecidableEq ι] (A V : Matrix ι ι ℂ)
    (hv : Vᴴ * V = 1) (p q : ι → ℂ)
    (h : A * (V * diagonal p * Vᴴ) = V * diagonal p * Vᴴ * A)
    (hq : ∀ i j, p i = p j → q i = q j) :
    A * (V * diagonal q * Vᴴ) = V * diagonal q * Vᴴ * A := by
  have hw : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have hh : Vᴴ * A * V * diagonal p = diagonal p * (Vᴴ * A * V) := by
    have hh := congrArg (fun M => Vᴴ * M * V) h
    simp only [Matrix.mul_assoc] at hh
    rw [← Matrix.mul_assoc Vᴴ V,hv,one_mul,mul_one] at hh
    simpa only [Matrix.mul_assoc] using hh
  have he := congrArg (fun M => V * M * Vᴴ) (arc_diagonal _ _ _ hh hq)
  simp only [Matrix.mul_assoc] at he
  rw [← Matrix.mul_assoc V Vᴴ,hw,one_mul,mul_one] at he
  simpa only [Matrix.mul_assoc] using he

theorem arc_joint (hx : E.PosDef) (hd : Q.PosDef)
    (h : K * (E ⊗ₖ Q) = (E ⊗ₖ Q) * K) (z : ℂ) :
    K * (arcPath hx z ⊗ₖ arcPath hd z) = (arcPath hx z ⊗ₖ arcPath hd z) * K := by
  let U := hx.isHermitian.eigenvectorUnitary.val
  let V := hd.isHermitian.eigenvectorUnitary.val
  let p := hx.isHermitian.eigenvalues
  let q := hd.isHermitian.eigenvalues
  have hu : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,
      show Uᴴ * U = 1 from hx.isHermitian.eigenvectorUnitary.property.1,
      show Vᴴ * V = 1 from hd.isHermitian.eigenvectorUnitary.property.1,
      one_kronecker_one]
  have he : E = U * diagonal (fun i => (p i : ℂ)) * Uᴴ := hx.isHermitian.spectral_theorem
  have hf : Q = V * diagonal (fun i => (q i : ℂ)) * Vᴴ := hd.isHermitian.spectral_theorem
  rw [he,hf,mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,
    ← conjTranspose_kronecker] at h
  unfold arcPath
  dsimp only
  rw [mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,← conjTranspose_kronecker]
  exact arc_conjugate K _ hu _ _ h (fun i j hij => arcValue_pair (hx.eigenvalues_pos i.1)
    (hd.eigenvalues_pos i.2) (hx.eigenvalues_pos j.1) (hd.eigenvalues_pos j.2) hij z)

end QuantumCommon
