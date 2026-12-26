import QuantumCommon.PulseRecoverFamilyAux

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Nonempty α] [Nonempty β]
variable (K : CPTPMap ι κ) (A : Matrix ι ι ℂ) (V : Matrix κ κ ℂ)
  {H : Matrix α α ℂ} {L : Matrix β β ℂ}
  {R P : Matrix ι ι ℂ} {S Q : Matrix κ κ ℂ}

theorem pulse_aux_rate (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : A * R * Aᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * S * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef)
    {J : Matrix κ κ ℂ} (hj : J * V = 1) (hn : S ≠ 0)
    (he : K.apply (A * R * Aᴴ) = V * S * Vᴴ) :
    pulseRate H = pulseRate L := by
  apply pulse_aux_eq K A V hh hl ho hp hq hk hs _ he
  intro hq'
  rw [hq',smul_zero] at hq
  have h := congrArg (fun T => J * T * Jᴴ) hq
  change J * (V * S * Vᴴ) * Jᴴ = J * 0 * Jᴴ at h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hj,Matrix.one_mul,
    Matrix.mul_assoc,← conjTranspose_mul,hj,conjTranspose_one,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul] at h
  exact hn h

theorem pulse_aux_rate_exact {U : ℂ → Matrix ι ι ℂ} {J : ℂ → Matrix κ κ ℂ}
    {V : Matrix κ κ ℂ} (hh : star H = H) (hl : star L = L)
    (ho : pulseRate H ≤ pulseRate L)
    (hp : U 1 * R * (U 1)ᴴ = (trace (exp H))⁻¹ • P)
    (hq : V * S * Vᴴ = (trace (exp L))⁻¹ • Q)
    (hk : K.apply P ≤ Q) (hs : Q.PosSemidef)
    (hj : J 1 * V = 1) (hn : S ≠ 0) (hr : R.PosSemidef)
    (hdata : K.apply R = S)
    (hf : pulseFamily K R U J 1 = fun j => K.kraus j * CFC.sqrt R) :
    pulseRate H = pulseRate L :=
  pulse_aux_rate K (U 1) V hh hl ho hp hq hk hs hj hn (pulse_family_exact K hr 1 hj hdata hf)

end QuantumCommon
