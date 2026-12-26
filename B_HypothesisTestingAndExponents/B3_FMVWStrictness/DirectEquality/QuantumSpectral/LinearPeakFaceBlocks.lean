import QuantumSpectral.LinearPeakFace

/-! A maximizing amplitude on a specified support determines both blocks of the state. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {ρ σ P Y : Space m} {f : ℝ}

theorem zero_corner_right {A R : Space m} (ha : A.PosSemidef) (hr : Rᴴ = R)
    (he : R*A*R = 0) : A*R = 0 := by
  obtain ⟨Z,hz⟩ := gram_root ha
  have h : (R*Z)*(R*Z)ᴴ = 0 := by
    rw [conjTranspose_mul,hr,← Matrix.mul_assoc,Matrix.mul_assoc R Z Zᴴ,hz,he]
  have eq : Zᴴ*R = 0 := by
    have t := congrArg conjTranspose (self_mul_conjTranspose_eq_zero.mp h)
    rwa [conjTranspose_mul,hr,conjTranspose_zero] at t
  rw [← hz,Matrix.mul_assoc,eq,mul_zero]

theorem rootFidelity_blocks (hρ : ρ ∈ flatStates m) (hy : Y*Yᴴ ≤ σ)
    (he : rootFidelity ρ σ ≤ f) (ha : CFC.sqrt ρ * Y = f • ρ)
    (hs : Pᴴ = P) (hp : P*CFC.sqrt ρ = CFC.sqrt ρ)
    (hP : ∃ V : Space m, P = V * CFC.sqrt ρ) :
    P*Y = f • CFC.sqrt ρ ∧ P*σ*P = f^2 • ρ ∧
    (1-P)*Y*P*(f • CFC.sqrt ρ) = (1-P)*σ*P := by
  let R := CFC.sqrt ρ
  have hr : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have rr : R*R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.1.nonneg
  obtain ⟨V,hv⟩ := hP
  have vr : V*ρ = R := by rw [← rr,← Matrix.mul_assoc,← hv,hp]
  have py : P*Y = f • R := by rw [hv,Matrix.mul_assoc,ha,Matrix.mul_smul,vr]
  have yP : Yᴴ*P = f • R := by
    have t := congrArg conjTranspose py
    rwa [conjTranspose_mul,hs,conjTranspose_smul,star_trivial,hr] at t
  have tr : rootFidelity ρ σ ≤ (CFC.sqrt ρ * Y).trace.re := by
    rw [ha,trace_smul,hρ.2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
    exact he
  have z := zero_corner_right (Matrix.le_iff.mp hy) hr (rootFidelity_face hy tr).2.2
  have zp : (σ - Y*Yᴴ)*P = 0 := by
    rw [← hs,hv,conjTranspose_mul,hr,← Matrix.mul_assoc,z,zero_mul]
  rw [Matrix.sub_mul,Matrix.mul_assoc,yP,sub_eq_zero] at zp
  refine ⟨py,?_,?_⟩
  · rw [Matrix.mul_assoc,zp,← Matrix.mul_assoc,py,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,rr,pow_two]
  · rw [Matrix.mul_assoc,Matrix.mul_smul,hp,Matrix.mul_assoc (1-P) σ,zp,Matrix.mul_assoc]

end QuantumSpectral

#print axioms QuantumSpectral.zero_corner_right
#print axioms QuantumSpectral.rootFidelity_blocks
