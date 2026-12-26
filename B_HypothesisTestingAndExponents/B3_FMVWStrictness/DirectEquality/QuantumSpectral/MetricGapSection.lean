import QuantumSpectral.Reading

/-! The square-root inverse on the support and a Gram lift of a compressed block. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {ρ σ P J : Space m} {f : ℝ}

structure RootSection (ρ P J : Space m) : Prop where
  hp : P.PosSemidef
  hj : J.PosSemidef
  pp : P*P=P
  pj : P*J=J
  pr : P*CFC.sqrt ρ=CFC.sqrt ρ
  jr : J*CFC.sqrt ρ=P
  rj : CFC.sqrt ρ*J=P

theorem rootSection_exists (_hρ : ρ.PosSemidef) : ∃ P J, RootSection ρ P J := by
  have h := (CFC.sqrt_nonneg ρ).posSemidef
  let U : Space m := h.isHermitian.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := h.isHermitian.eigenvectorUnitary.property.1
  let e := h.isHermitian.eigenvalues
  let p (i : Fin m) : ℝ := if e i = 0 then 0 else 1
  let j (i : Fin m) : ℝ := (e i)⁻¹
  let D (v : Fin m → ℝ) : Space m := diagonal (fun i => (v i : ℂ))
  let F (v : Fin m → ℝ) := U * D v * Uᴴ
  have ps (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) : (F v).PosSemidef := by
    have hp : (D v).PosSemidef :=
      PosSemidef.diagonal (fun i => Complex.real_le_real.mpr (hv i))
    exact hp.mul_mul_conjTranspose_same U
  have prod (v w : Fin m → ℝ) : F v * F w = F (fun i => v i * w i) := by
    unfold F D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hl,
      Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
    simp only [Complex.ofReal_mul]
  have he : CFC.sqrt ρ = F e := h.isHermitian.spectral_theorem
  refine ⟨F p, F j, ps p (by intro i; unfold p; split <;> simp),
    ps j (fun i => inv_nonneg.mpr (h.eigenvalues_nonneg i)), ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [he, prod]
    apply congrArg F
    funext i
    by_cases hi : e i = 0 <;> simp [p, j, hi]

theorem RootSection.jp (s : RootSection ρ P J) : J*P=J := by
  have k := congrArg conjTranspose s.pj
  rwa [conjTranspose_mul, s.hp.isHermitian.eq, s.hj.isHermitian.eq] at k

theorem RootSection.block (s : RootSection ρ P J) (hρ : ρ.PosSemidef)
    (h : P*σ*P = f^2 • ρ) : J*σ*J = f^2 • P := by
  have k := congrArg (fun A : Space m => J*A*J) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s.jp, Matrix.mul_assoc, s.pj,
    Matrix.mul_smul, Matrix.smul_mul] at k
  have eq : J*ρ*J = P := by
    calc
      _ = J*(CFC.sqrt ρ * CFC.sqrt ρ)*J := by rw [CFC.sqrt_mul_sqrt_self _ hρ.nonneg]
      _ = P := by rw [← Matrix.mul_assoc, s.jr, s.pr, s.rj]
  rwa [eq] at k

/-- Expanding the positive residual gives a Schur bound without an invertibility assumption. -/
private theorem section_residual {D : Space m} (hd : Dᴴ = D) (hσ : σ.PosSemidef)
    (h : D*σ*D*D=D) : (σ*D)*(σ*D)ᴴ ≤ σ := by
  have hs := hσ.isHermitian.eq
  have e : (σ*D*D)*σ*(D*D*σ)=σ*D*D*σ := by
    calc
      _ = σ*D*(D*σ*D*D)*σ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  have t := hσ.mul_mul_conjTranspose_same (1-σ*D*D)
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul, hd, hs,
    ← Matrix.mul_assoc D D σ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, e] at t
  rw [conjTranspose_mul, hd, hs, Matrix.le_iff, ← Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc, sub_self, sub_zero] using t

/-- The affine lift agrees with the normalized column on the exact compression slice. -/
theorem section_formula (s : RootSection ρ P J) (hρ : ρ.PosSemidef) (hf : 0 < f)
    (h : P*σ*P = f^2 • ρ) :
    f • CFC.sqrt ρ + f⁻¹ • ((1-P)*σ*P*J) = σ * (f⁻¹ • J) := by
  have h1 : ρ*J = CFC.sqrt ρ := by
    calc
      _ = CFC.sqrt ρ * CFC.sqrt ρ * J := by rw [CFC.sqrt_mul_sqrt_self _ hρ.nonneg]
      _ = CFC.sqrt ρ := by rw [Matrix.mul_assoc, s.rj, ← s.jr, ← Matrix.mul_assoc, s.rj, s.pr]
  have h2 : P*σ*J = f^2 • CFC.sqrt ρ := by
    have ht := congrArg (fun A : Space m => A * J) h
    rwa [Matrix.mul_assoc, s.pj, Matrix.smul_mul, h1] at ht
  have h3 : f⁻¹ * f^2 = f := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
  rw [Matrix.mul_assoc ((1-P)*σ) P J, s.pj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    h2, smul_sub, smul_smul, h3, add_sub_cancel, Matrix.mul_smul]

theorem section_lift (s : RootSection ρ P J) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hf : 0 < f) (h : P*σ*P = f^2 • ρ) :
    let Y := f • CFC.sqrt ρ + f⁻¹ • ((1-P)*σ*P*J)
    Y*Yᴴ ≤ σ := by
  dsimp only
  rw [section_formula s hρ hf h]
  apply section_residual _ hσ
  · have e : (f⁻¹ • J)*σ*(f⁻¹ • J) = P := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, s.block hρ h,
        smul_smul, smul_smul, ← pow_two, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hf.ne'),
        one_smul]
    rw [e, Matrix.mul_smul, s.pj]
  · rw [conjTranspose_smul, star_trivial, s.hj.isHermitian.eq]

end QuantumSpectral

#print axioms QuantumSpectral.RootSection
#print axioms QuantumSpectral.rootSection_exists

#print axioms QuantumSpectral.RootSection.jp
#print axioms QuantumSpectral.RootSection.block
#print axioms QuantumSpectral.section_formula
#print axioms QuantumSpectral.section_lift
