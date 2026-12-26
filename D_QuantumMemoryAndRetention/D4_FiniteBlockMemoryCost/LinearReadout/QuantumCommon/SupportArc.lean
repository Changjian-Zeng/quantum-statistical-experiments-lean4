import QuantumCommon.ArcWord

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

def supportValue (p : ℝ) (z : ℂ) : ℂ := if p = 0 then 0 else arcValue p z

theorem supportValue_one {p : ℝ} (hp : 0 ≤ p) : supportValue p 1 = p := by
  by_cases h : p = 0
  · simp [h,supportValue]
  · simp only [supportValue, ite_eq_right h, arcValue, mul_one, ← Complex.ofReal_exp,
      Real.exp_log (lt_of_le_of_ne hp (Ne.symm h))]

theorem supportValue_pair {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : (p:ℂ) * q = (r:ℂ) * s) (z : ℂ) :
    supportValue p z * supportValue q z = supportValue r z * supportValue s z := by
  have hh : p*q = r*s := Complex.ofReal_injective (by simpa using he)
  by_cases ht : p*q = 0
  · have aux (x y : ℝ) (h : x*y = 0) : supportValue x z * supportValue y z = 0 := by
      rcases mul_eq_zero.mp h with h|h <;> simp [supportValue,h]
    rw [aux p q ht,aux r s (hh.symm.trans ht)]
  have hv := mul_ne_zero_iff.mp ht
  have hw := mul_ne_zero_iff.mp (show r*s ≠ 0 from hh ▸ ht)
  simp only [supportValue,ite_eq_right hv.1,ite_eq_right hv.2,ite_eq_right hw.1,ite_eq_right hw.2]
  exact arcValue_pair (lt_of_le_of_ne hp hv.1.symm) (lt_of_le_of_ne hq hv.2.symm)
    (lt_of_le_of_ne hr hw.1.symm) (lt_of_le_of_ne hs hw.2.symm) he z

def supportPath (h : E.PosSemidef) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  V * diagonal (fun i => supportValue (h.isHermitian.eigenvalues i) z) * Vᴴ

theorem supportPath_one (h : E.PosSemidef) : supportPath h 1 = E := by
  have he (i) := supportValue_one (h.eigenvalues_nonneg i)
  simp only [supportPath,he]
  exact h.isHermitian.spectral_theorem.symm

set_option maxRecDepth 6000 in
theorem supportPath_zero (h : E.PosSemidef) (hp : P.IsHermitian) (he : P * E = E)
    (hf : ∃ B, E * B = P) : supportPath h 0 = P := by
  let V : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary.val
  let p := h.isHermitian.eigenvalues
  let R := diagonal (fun i => (p i : ℂ))
  let S := diagonal (fun i => supportValue (p i) 0)
  let C := diagonal (fun i => (p i : ℂ)⁻¹)
  have hv : Vᴴ * V = 1 := h.isHermitian.eigenvectorUnitary.property.1
  have hs : E = V * R * Vᴴ := h.isHermitian.spectral_theorem
  have hsr : S * R = R := by
    ext i j
    unfold S R
    rw [diagonal_mul]
    by_cases h0 : p i = 0
    · simp [supportValue,h0,diagonal_apply]
    · simp [supportValue,h0,arcValue]
  have hcr : R * C = S := by
    ext i j
    unfold S C R
    rw [diagonal_mul]
    by_cases hj : i = j
    · subst j
      by_cases hi : p i = 0
      · simp [supportValue,hi]
      · simp [supportValue,hi,arcValue,Complex.ofReal_ne_zero.mpr hi]
    · simp [hj]
  have h1 : (V * S * Vᴴ) * E = E := by
    rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,one_mul,← Matrix.mul_assoc S R,hsr]
  have h2 : E * (V * C * Vᴴ) = V * S * Vᴴ := by
    rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,one_mul,← Matrix.mul_assoc R C,hcr]
  obtain ⟨B,hb⟩ := hf
  have ha : V * S * Vᴴ * P = P := by rw [← hb, ← Matrix.mul_assoc,h1]
  have h4 : V * S * Vᴴ * P = V * S * Vᴴ := by
    have hc : E * P = E := by
      simpa only [conjTranspose_mul,h.isHermitian.eq,hp.eq] using congrArg Matrix.conjTranspose he
    have hce : (V * C * Vᴴ) * E = V * S * Vᴴ := by
      rw [hs]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V,hv,one_mul,← Matrix.mul_assoc C R]
      have hh : C * R = R * C := by
        unfold C R
        rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
        congr 1
        funext i; ring
      rw [hh,hcr]
    rw [← hce, Matrix.mul_assoc _ E P,hc]
  exact h4.symm.trans ha

theorem support_joint (hx : E.PosSemidef) (hd : Q.PosSemidef)
    (h : K * (E ⊗ₖ Q) = (E ⊗ₖ Q) * K) (z : ℂ) :
    K * (supportPath hx z ⊗ₖ supportPath hd z) = (supportPath hx z ⊗ₖ supportPath hd z) * K := by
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
  unfold supportPath
  dsimp only
  rw [mul_kronecker_mul,mul_kronecker_mul,diagonal_kronecker_diagonal,← conjTranspose_kronecker]
  exact arc_conjugate K _ hu _ _ h (fun i j hij => supportValue_pair (hx.eigenvalues_nonneg i.1)
    (hd.eigenvalues_nonneg i.2) (hx.eigenvalues_nonneg j.1) (hd.eigenvalues_nonneg j.2) hij z)

end QuantumCommon
