import QuantumCommon.OrbitEntries

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {P Q : Matrix (Fin 2) (Fin 2) ℂ}

theorem orbit_ordered (hp : P.PosDef) :
    ∃ (p : Fin 2 → ℝ) (U : Matrix (Fin 2) (Fin 2) ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * P * U = orbitDiag p ∧ 0 < p 1 ∧ p 1 ≤ p 0 := by
  let h := hp.isHermitian
  let V := h.eigenvectorUnitary.val
  have hV : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hV' : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have hvd : P = V * orbitDiag h.eigenvalues * Vᴴ := h.spectral_theorem
  have hd : Vᴴ * P * V = orbitDiag h.eigenvalues := by
    calc
      _ = Vᴴ * (V * orbitDiag h.eigenvalues * Vᴴ) * V := by
        exact congrArg (fun A => Vᴴ * A * V) hvd
      _ = _ := by simp only [← mul_assoc,hV,one_mul]; rw [mul_assoc,hV,mul_one]
  have hex : ∃ e : Equiv.Perm (Fin 2), h.eigenvalues (e 1) ≤ h.eigenvalues (e 0) := by
    rcases le_total (h.eigenvalues 1) (h.eigenvalues 0) with hl|hl
    · exact ⟨Equiv.refl _,hl⟩
    · exact ⟨Equiv.swap 0 1,by simpa using hl⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨h.eigenvalues ∘ e,V.submatrix id e,?_,?_,?_,hp.eigenvalues_pos _,he⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      hV,submatrix_one_equiv]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.bijective,hV']
    rfl
  · have hde := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.submatrix e e) hd
    simp only [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id,orbitDiag,submatrix_diagonal_equiv] at hde
    rw [conjTranspose_submatrix]
    exact hde

theorem orbit_nonzero_entries (hp : P.PosDef) (hq : Q.PosSemidef)
    (hne : P * Q ≠ Q * P) :
    ∃ (p : Fin 2 → ℝ) (U : Matrix (Fin 2) (Fin 2) ℂ), Uᴴ * U = 1 ∧
    Uᴴ * P * U = orbitDiag p ∧ 0 < p 1 ∧ p 1 < p 0 ∧
    (Uᴴ * Q * U) 0 1 ≠ 0 ∧ ∀ i, (Uᴴ * Q * U) i 0 ≠ 0 := by
  obtain ⟨p,U,hv,hu,hd,h1,hl⟩ := orbit_ordered hp
  let B := Uᴴ * Q * U
  have hb : B.PosSemidef := hq.conjTranspose_mul_mul_same U
  have hc : orbitDiag p * B ≠ B * orbitDiag p := by
    intro he
    rw [← hd] at he
    have hh := congrArg (fun A => U * A * Uᴴ) he
    apply hne
    dsimp only [B] at hh
    simp only [mul_assoc] at hh
    simpa only [← mul_assoc,hu,one_mul,mul_one] using hh
  have ha : p 1 ≠ p 0 := by
    intro he
    apply hc
    ext i j
    rw [orbitDiag,diagonal_mul,mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [he,mul_comm]
  have h01 : B 0 1 ≠ 0 := by
    intro he
    have h10 : B 1 0 = 0 := by
      rw [← hb.isHermitian.eq,conjTranspose_apply,he,star_zero]
    apply hc
    ext i j
    rw [orbitDiag,diagonal_mul,mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [he,h10,mul_comm]
  have h10 : B 1 0 ≠ 0 := by
    rw [← hb.isHermitian.eq,conjTranspose_apply]
    exact star_ne_zero.mpr h01
  refine ⟨p,U,hv,hd,h1,lt_of_le_of_ne hl ha,h01,?_⟩
  change ∀ i, B i 0 ≠ 0
  intro i
  fin_cases i
  · change B 0 0 ≠ 0
    intro hz
    have he : B *ᵥ Pi.single (0 : Fin 2) 1 = 0 := by
      apply hb.dotProduct_mulVec_zero_iff.mp
      simp [dotProduct,Fin.sum_univ_two,hz]
    apply h10
    simpa [col_apply] using congrFun he 1
  · exact h10

end QuantumCommon
