import QuantumCommon.OrderScaleFace
import QuantumCommon.CalibBound
import QuantumCommon.MaskShort

/-! Orthogonal positive residuals can be dropped from a support bound
when the tested operator annihilates that residual. -/
namespace QuantumCommon
open Matrix QCert Real
open scoped ComplexOrder Kronecker MatrixOrder
set_option maxHeartbeats 1500000

private theorem face_support_core {H : Type} [Fintype H] [DecidableEq H]
    {P D U Z : Sq H} {δ : ℝ} (hp : P.PosSemidef)
    (hd : D.PosSemidef) (hu : U.PosSemidef) (hdu : D*U = 0)
    (hδ : 0 < δ) (hg : (D+U-(δ:ℂ) • P).PosSemidef)
    (hpz : P*Z = Z) (hdz : D*Z = 0) :
    LinearMap.range Z.mulVecLin ≤ LinearMap.range U.mulVecLin := by
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.range (D+U).mulVecLin := by
    apply range_le_of_scaled_bound hp (hd.add hu) (t := log δ⁻¹)
    have hs := hg.smul (show (0:ℂ) ≤ ((δ⁻¹:ℝ):ℂ) by exact_mod_cast (inv_pos.mpr hδ).le)
    rw [smul_sub,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hδ.ne',Complex.ofReal_one,
      one_smul] at hs
    rwa [exp_log (inv_pos.mpr hδ)]
  have hc (j : H) : ∃ u, (D+U) *ᵥ u = Zᵀ j := by
    apply hle
    refine ⟨Zᵀ j,?_⟩
    exact funext fun i => congrArg (fun A : Sq H => A i j) hpz
  choose v hv using hc
  let Y := Matrix.of fun i j => v j i
  have he : Z = (D+U)*Y := by
    ext i j
    exact (congrFun (hv j) i).symm
  have hy : D*(D*Y) = 0 := by
    rwa [he,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc D U,hdu,
      Matrix.zero_mul,add_zero] at hdz
  have h0 : D*Y = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,hd.1.eq,Matrix.mul_assoc,hy,Matrix.mul_zero]
  rw [he, Matrix.add_mul,h0,zero_add]
  rintro _ ⟨z,rfl⟩
  exact ⟨Y *ᵥ z,Matrix.mulVec_mulVec z _ _⟩

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E F U : Sq J} {Z : Sq (I × J)} {c δ : ℝ}

theorem face_tilt (he : E*E = E) (hf : F.IsHermitian) (hff : F*F = F)
    (hd : ((c:ℂ) • F - F*E*F).PosSemidef)
    (hu : U.PosSemidef) (hdu : ((c:ℂ) • F - F*E*F)*U = 0)
    (hδ : 0 < δ) (hg : ((c:ℂ) • F - F*E*F + U - (δ:ℂ) • F).PosSemidef)
    (hz : Z.PosSemidef) (hF : ((1:Sq I) ⊗ₖ F)*Z = Z)
    (ht : c*Z.trace.re ≤ (((1:Sq I) ⊗ₖ E)*Z*((1:Sq I) ⊗ₖ E)).trace.re) :
    ∃ t : ℝ, (tiltRow ((1:Sq I) ⊗ₖ U) t-Z).PosSemidef := by
  have h₁ : (1:Sq I).PosSemidef := Matrix.PosSemidef.one
  have hp : F.PosSemidef := by
    simpa only [hf.eq,hff] using Matrix.posSemidef_self_mul_conjTranspose F
  have hr : LinearMap.range Z.mulVecLin ≤ LinearMap.range ((1:Sq I) ⊗ₖ U).mulVecLin := by
    refine face_support_core (h₁.kronecker hp) (h₁.kronecker hd) (h₁.kronecker hu) ?_ hδ ?_
      hF ((face_trace he hf hd hz hF).2 ht)
    · rw [← mul_kronecker_mul,hdu]
      ext ⟨i,j⟩ ⟨k,l⟩
      change _ * (0:ℂ) = 0
      exact mul_zero _
    · have e : (1:Sq I) ⊗ₖ ((c:ℂ) • F - F*E*F + U - (δ:ℂ) • F) =
          (1:Sq I) ⊗ₖ ((c:ℂ) • F - F*E*F) + (1:Sq I) ⊗ₖ U - (δ:ℂ) • ((1:Sq I) ⊗ₖ F) := by
        ext ⟨i,j⟩ ⟨k,l⟩
        simp only [kroneckerMap_apply, Matrix.sub_apply,Matrix.add_apply,
          Matrix.smul_apply,smul_eq_mul]
        ring
      rw [← e]
      exact h₁.kronecker hg
  obtain ⟨b,hb,hb'⟩ := calib_dominated hz (h₁.kronecker hu) hr
  refine ⟨log (1+b),?_⟩
  rw [tiltRow,exp_log (by positivity : 0 < 1+b),Complex.ofReal_add,Complex.ofReal_one,
    add_smul, one_smul,add_sub_assoc]
  exact (h₁.kronecker hu).add (Matrix.le_iff.mp hb')

end QuantumCommon
