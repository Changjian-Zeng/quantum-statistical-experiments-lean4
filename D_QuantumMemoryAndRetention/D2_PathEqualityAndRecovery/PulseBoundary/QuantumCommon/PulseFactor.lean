import QuantumCommon.PulseOrder
import QuantumCommon.PulseReturnActual
import QuantumCommon.PulseReturnActive
import QuantumCommon.PulseWordRegularInv
import QuantumCommon.PulseRecoverFamilyGauge
import QuantumCommon.PulseRecoverFamilyGaugeEdge

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


variable {I τ : Type} [Fintype τ] [DecidableEq τ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {z : ℂ} {W : ℝ → Matrix τ τ ℂ} {ω : Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


variable {K : CPTPMap (ι × τ) (κ × τ)} {D : Matrix τ τ ℂ}
  {T : ℂ → Fin K.krausLen → Matrix (κ × τ) (ι × τ) ℂ}
  {Λ : Set ℂ}

open Complex.HadamardThreeLines
variable {A : ℂ → Matrix ι ι ℂ} {B : ℂ → Matrix κ κ ℂ} {C : ℂ → Matrix τ τ ℂ}
  {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}

structure PulseFactor (Ω : Set ℂ) (A : ℂ → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : Prop where
  regular : pulseRegular Ω A
  inverse : ∃ E, pulseRegular Ω E ∧ ∀ z ∈ verticalClosedStrip 0 1, A z * E z = 1
  origin : A 0 = 1
  slope : HasDerivAt A ((2:ℂ)⁻¹ • M) 0
  unit : ∀ t : ℝ, star (A (t*Complex.I)) * A (t*Complex.I) = 1

theorem PulseFactor.reverse (h : PulseFactor Ω A M) (hm : star M = M) :
    ∃ J, pulseRegular Ω J ∧
      ∀ z ∈ verticalClosedStrip 0 1, J z * pulseNormalize M (A z) z = 1 := by
  obtain ⟨E,hr,he⟩ := h.inverse
  exact ⟨_,hr.inverse hm,fun z hz => pulse_normalize_left M z (he z hz)⟩

theorem PulseFactor.unit_inv (h : PulseFactor Ω A M)
    {J : ℂ → Matrix ι ι ℂ}
    (hj : ∀ z ∈ verticalClosedStrip 0 1, J z * pulseNormalize M (A z) z = 1)
    (t : ℝ) :
    J (t * Complex.I) = (pulseAux M A t)ᴴ := by
  obtain ⟨_,_,_,hu⟩ := pulse_aux_gauge h.origin h.slope h.unit
  have he : pulseAux M A t * (pulseAux M A t)ᴴ = 1 := (hu t).2
  have hf : J (t*Complex.I) * pulseAux M A t = 1 :=
    hj (t*Complex.I) (by simp [verticalClosedStrip])
  exact calc
    _ = J (t*Complex.I) * (pulseAux M A t * (pulseAux M A t)ᴴ) := by rw [he,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hf,Matrix.one_mul]

theorem pulse_factor_const :
    PulseFactor Ω (fun _ => (1 : Matrix ι ι ℂ)) 0 := by
  refine ⟨pulseRegular.const _,⟨_,pulseRegular.const 1,by simp⟩,rfl,?_,by simp⟩
  simpa using (hasDerivAt_const (0:ℂ) (1 : Matrix ι ι ℂ))

end QuantumCommon
