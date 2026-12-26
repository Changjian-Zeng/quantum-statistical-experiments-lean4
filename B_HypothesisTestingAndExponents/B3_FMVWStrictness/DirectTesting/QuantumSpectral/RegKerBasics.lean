import arc.UsePower

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Topology
variable {d : ℕ} {X S : Space d}

theorem reg_diag_shift {U : Space d} {v : Fin d → ℝ}
    (uh : U*Uᴴ=1) (hd : S = U * diagonal (fun i => (v i : ℂ)) * Uᴴ) (t : ℝ) :
    S + t • 1 = U * diagonal (fun i => ((v i+t : ℝ) : ℂ)) * Uᴴ := by
  have e : diagonal (fun i => ((v i+t : ℝ) : ℂ)) =
      diagonal (fun i => (v i : ℂ)) + t • (1 : Space d) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Complex.real_smul]
    simp [h]
  rw [e,Matrix.mul_add,Matrix.add_mul,← hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,uh]

theorem reg_power_restrict {U : Space d} {v : Fin d → ℝ}
    (ps : S.PosSemidef) (hu : Uᴴ*U=1) (uh : U*Uᴴ=1)
    (hd : S = U * diagonal (fun i => (v i : ℂ)) * Uᴴ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    matPosRpow (S+t • 1) s * supportProj S =
      U * diagonal (fun i => ((if 0 < v i then (v i+t)^s else 0 : ℝ) : ℂ)) * Uᴴ := by
  have pn := ps.add (Matrix.PosSemidef.one.smul ht)
  rw [supportProj,matPosRpow_eq_of_unitary_diag pn.isHermitian hu uh _ (reg_diag_shift uh hd t),
    matPosRpow_eq_of_unitary_diag ps.isHermitian hu uh v hd,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one,
    Matrix.mul_assoc U,diagonal_mul_diagonal]
  congr 3
  funext i
  by_cases h : 0 < v i
  · simp [h,add_pos_of_pos_of_nonneg h ht]
  simp [h]

theorem reg_supported_lim (ps : S.PosSemidef) (s : ℝ) {e : ℕ → ℝ} (pe : ∀ i, 0 ≤ e i)
    (ze : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => matPosRpow (S+e i • 1) s * supportProj S) atTop (𝓝 (matPosRpow S s)) := by
  let U : Space d := ps.isHermitian.eigenvectorUnitary
  let v := ps.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := ps.isHermitian.eigenvectorUnitary.property.1
  have uh : U * Uᴴ = 1 := ps.isHermitian.eigenvectorUnitary.property.2
  have hd : S = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := isHermitian_spectral_eq ps.isHermitian
  let w (t : ℝ) := fun i => ((if 0 < v i then (v i+t)^s else 0 : ℝ) : ℂ)
  have l : Tendsto (fun i => w (e i)) atTop (𝓝 (w 0)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : 0 < v j
    · simp only [w,h,↓reduceIte]
      exact (Complex.continuous_ofReal.tendsto _).comp
        (((tendsto_const_nhds (x := v j)).add ze).rpow_const (Or.inl (by simpa using h.ne')))
    simp only [w,h,↓reduceIte]
    exact tendsto_const_nhds
  have c : Continuous (fun a : Fin d → ℂ => U * diagonal a * Uᴴ) := by
    have cd : Continuous (fun a : Fin d → ℂ => diagonal a) := by
      apply continuous_matrix
      intro i j
      by_cases h : i = j
      · subst j; simp; fun_prop
      simp [h]; exact continuous_const
    exact (continuous_const.mul cd).mul continuous_const
  simpa only [Function.comp_def,w,add_zero,reg_power_restrict ps hu uh hd (pe _),
    matPosRpow_eq_of_unitary_diag ps.isHermitian hu uh v hd] using (c.tendsto _).comp l

end QuantumSpectral

#print axioms QuantumSpectral.reg_diag_shift
#print axioms QuantumSpectral.reg_power_restrict
#print axioms QuantumSpectral.reg_supported_lim
