import QuantumCommon.PulseRecoverFamily

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (K : CPTPMap ι κ) {R P : Matrix ι ι ℂ} {S Q : Matrix κ κ ℂ}
  {U : ℂ → Matrix ι ι ℂ} {J : ℂ → Matrix κ κ ℂ}

theorem pulse_family_scale (A : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hp : A*R*Aᴴ = (c:ℂ) • P) (hq : V*S*Vᴴ = (c:ℂ) • Q) (hk : K.apply P ≤ Q) :
    K.apply (A*R*Aᴴ) ≤ V*S*Vᴴ := by
  rw [hp,hq,K.apply_smul]
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).smul
    (show 0 ≤ (c:ℂ) from Complex.nonneg_iff.mpr ⟨hc,rfl⟩)
  simpa only [smul_sub,sub_nonneg] using h.nonneg

theorem pulse_family_root (A : Matrix ι ι ℂ) (hr : R.PosSemidef) :
    (A * CFC.sqrt R) * (A * CFC.sqrt R)ᴴ = A * R * Aᴴ := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1
  rw [conjTranspose_mul,hh.eq,← Matrix.mul_assoc,Matrix.mul_assoc A (CFC.sqrt R) (CFC.sqrt R),
    CFC.sqrt_mul_sqrt_self _ hr.nonneg]

theorem pulse_family_edge (hr : R.PosSemidef) (hs : S.PosSemidef) (z : ℂ)
    {V : Matrix κ κ ℂ} (hb : K.apply (U z * R * (U z)ᴴ) ≤ V * S * Vᴴ) (hj : J z * V = 1) :
    ∃ (L O : Matrix ι ι ℂ) (E M : Matrix κ κ ℂ),
      O * Oᴴ = 1 ∧ K.apply (L * Lᴴ) ≤ M * Mᴴ ∧ (E*M) * (E*M)ᴴ = S ∧
      pulseFamily K R U J z = fun j => E * K.kraus j * L * O := by
  refine ⟨U z * CFC.sqrt R,1,J z,V * CFC.sqrt S,by simp,?_,?_,?_⟩
  · rwa [pulse_family_root _ hr,pulse_family_root _ hs]
  · rw [← Matrix.mul_assoc,pulse_family_root _ hs,hj,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  · funext j
    simp only [pulseFamily,Matrix.mul_one,Matrix.mul_assoc]

end QuantumCommon
