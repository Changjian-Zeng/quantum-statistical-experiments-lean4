import Power

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace QCert

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ρ σ : Sq I} {τ ω : Sq J}

/-- The sandwiched matrix for strictly positive density operators. -/
def sandMat (ρ σ : Sq I) (α : ℝ) : Sq I :=
  mpow σ ((1-α)/(2*α)) * ρ * mpow σ ((1-α)/(2*α))

def sandTrace (ρ σ : Sq I) (α : ℝ) : ℂ :=
  trace (mpow (sandMat ρ σ α) α)

/-- The sandwiched Rényi formula, used on faithful states at 1 < α < 2.
    No limiting interpretation is imposed on the total expression at α = 1. -/
def renyi (ρ σ : Sq I) (α : ℝ) : ℝ :=
  Real.log (sandTrace ρ σ α).re / (α - 1)

theorem sandMat_posDef (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    (sandMat ρ σ α).PosDef := by
  have hp := mpow_posDef hs ((1-α)/(2*α))
  have h := hp.isUnit.posDef_star_right_conjugate_iff.mpr hr
  rw [Matrix.star_eq_conjTranspose, hp.1.eq] at h
  exact h

theorem sandTrace_pos [Nonempty I] (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    0 < sandTrace ρ σ α :=
  (mpow_posDef (sandMat_posDef hr hs α) α).trace_pos

theorem sandTrace_real [Nonempty I] (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    0 < (sandTrace ρ σ α).re ∧ (sandTrace ρ σ α).im = 0 := by
  obtain ⟨hp,hz⟩ := Complex.pos_iff.mp (sandTrace_pos hr hs α)
  exact ⟨hp,hz.symm⟩

theorem sandMat_transpose (hs : σ.PosDef) (ρ : Sq I) (α : ℝ) :
    sandMat ρᵀ σᵀ α = (sandMat ρ σ α)ᵀ := by
  unfold sandMat
  rw [mpow_transpose hs,transpose_mul,transpose_mul,Matrix.mul_assoc]

theorem sandTrace_transpose (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    sandTrace ρᵀ σᵀ α = sandTrace ρ σ α := by
  unfold sandTrace
  rw [sandMat_transpose hs,mpow_transpose (sandMat_posDef hr hs α),trace_transpose]

theorem sandMat_tensor (hs : σ.PosDef) (ho : ω.PosDef)
    (ρ : Sq I) (τ : Sq J) (α : ℝ) :
    sandMat (ρ ⊗ₖ τ) (σ ⊗ₖ ω) α = sandMat ρ σ α ⊗ₖ sandMat τ ω α := by
  unfold sandMat
  rw [mpow_tensor hs ho,mul_kronecker_mul,mul_kronecker_mul]

theorem sandTrace_tensor (hr : ρ.PosDef) (hs : σ.PosDef)
    (ht : τ.PosDef) (ho : ω.PosDef) (α : ℝ) :
    sandTrace (ρ ⊗ₖ τ) (σ ⊗ₖ ω) α = sandTrace ρ σ α * sandTrace τ ω α := by
  unfold sandTrace
  rw [sandMat_tensor hs ho, mpow_tensor (sandMat_posDef hr hs α) (sandMat_posDef ht ho α),
    trace_kronecker]

theorem renyi_transpose (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    renyi ρᵀ σᵀ α = renyi ρ σ α := by
  unfold renyi
  rw [sandTrace_transpose hr hs]

theorem renyi_tensor [Nonempty I] [Nonempty J] (hr : ρ.PosDef) (hs : σ.PosDef)
    (ht : τ.PosDef) (ho : ω.PosDef) (α : ℝ) :
    renyi (ρ ⊗ₖ τ) (σ ⊗ₖ ω) α = renyi ρ σ α + renyi τ ω α := by
  obtain ⟨hr',hz⟩ := sandTrace_real hr hs α
  have ht' := (sandTrace_real ht ho α).1
  unfold renyi
  rw [sandTrace_tensor hr hs ht ho, Complex.mul_re, hz, zero_mul, sub_zero,
    Real.log_mul hr'.ne' ht'.ne', add_div]

theorem sandTrace_pair (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    sandTrace (ρ ⊗ₖ ρᵀ) (σ ⊗ₖ σᵀ) α = sandTrace (ρᵀ ⊗ₖ ρᵀ) (σᵀ ⊗ₖ σᵀ) α := by
  rw [sandTrace_tensor hr hs hr.transpose hs.transpose,
    sandTrace_tensor hr.transpose hs.transpose hr.transpose hs.transpose,
    sandTrace_transpose hr hs]

theorem renyi_pair (hr : ρ.PosDef) (hs : σ.PosDef) (α : ℝ) :
    renyi (ρ ⊗ₖ ρᵀ) (σ ⊗ₖ σᵀ) α = renyi (ρᵀ ⊗ₖ ρᵀ) (σᵀ ⊗ₖ σᵀ) α := by
  unfold renyi
  rw [sandTrace_pair hr hs α]

end QCert
#print axioms QCert.sandMat
#print axioms QCert.sandTrace
#print axioms QCert.renyi
#print axioms QCert.sandMat_posDef
#print axioms QCert.sandTrace_pos
#print axioms QCert.sandTrace_real
#print axioms QCert.sandMat_transpose
#print axioms QCert.sandTrace_transpose
#print axioms QCert.sandMat_tensor
#print axioms QCert.sandTrace_tensor
#print axioms QCert.renyi_transpose
#print axioms QCert.renyi_tensor
#print axioms QCert.sandTrace_pair
#print axioms QCert.renyi_pair
