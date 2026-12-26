import QuantumCommon.MaskEndpoint
import BlockDiagMemory.Basic

/-! The endpoint witness is the greatest positive suboperator of A
supported on the range of B, not only a trace maximizer. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B V Z : Sq I} {a b : I → ℝ}

theorem range_le_of_scaled_bound (hz : Z.PosSemidef) (hb : B.PosSemidef) {t : ℝ}
    (hbz : ((Real.exp t : ℂ) • B - Z).PosSemidef) :
    LinearMap.range Z.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  intro u hu
  by_cases h : u = 0
  · rw [h]
    exact Submodule.zero_mem _
  obtain ⟨c,hc,hcz⟩ := exists_pos_smul_vecProj_le_of_mem_range hz hu h
  have hp : ((Real.exp t : ℂ) • B).PosSemidef :=
    hb.smul (show (0:ℂ) ≤ (Real.exp t : ℂ) by exact_mod_cast (Real.exp_pos t).le)
  obtain ⟨x,hx⟩ := mem_range_of_pos_smul_vecProj_le hp hc (loewnerLE_trans hcz hbz)
  refine ⟨(Real.exp t : ℂ) • x, ?_⟩
  rw [mulVecLin_apply, Matrix.mulVec_smul]
  rwa [mulVecLin_apply, Matrix.smul_mulVec] at hx

private theorem short_projector (hv : IsUnit V) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    ∃ Y : Sq I, Y * B = B ∧ Y * A * Yᴴ = shortBlock V a b := by
  let P := diagonal (fun i => if 0 < b i then (1 : ℂ) else 0)
  let Y := V * P * V⁻¹
  have hP : Pᴴ = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : 0 < b i <;> simp [P, h]
    · simp [P, hij, Ne.symm hij]
  have hB : P * diagonal (fun i => (b i : ℂ)) = diagonal (fun i => (b i : ℂ)) := by
    unfold P
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases (hb i).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  have hA : P * diagonal (fun i => (a i : ℂ)) * Pᴴ =
      diagonal (fun i => if 0 < b i then (a i : ℂ) else 0) := by
    rw [hP]
    unfold P
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 0 < b i <;> simp [h]
  have he : Y * V = V * P := by
    unfold Y
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv), Matrix.mul_one]
  refine ⟨Y, ?_, ?_⟩
  · rw [eb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc V P, hB]
  · rw [ea, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
    have he' : Vᴴ * Yᴴ = Pᴴ * Vᴴ := by
      rw [← conjTranspose_mul, he, conjTranspose_mul]
    rw [Matrix.mul_assoc _ Vᴴ Yᴴ, he', shortBlock, ← hA]
    simp only [Matrix.mul_assoc]

theorem short_greatest (hv : IsUnit V) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    (hz : Z.PosSemidef) (haz : (A-Z).PosSemidef)
    (hr : LinearMap.range Z.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    (shortBlock V a b - Z).PosSemidef := by
  obtain ⟨Y,hbY,haY⟩ := short_projector hv hb ea eb
  have hy : Y * Z = Z := by
    have hu (x : I → ℂ) : (Y * Z) *ᵥ x = Z *ᵥ x := by
      obtain ⟨w,hw⟩ := hr (show Z *ᵥ x ∈ LinearMap.range Z.mulVecLin from ⟨x,rfl⟩)
      rw [mulVecLin_apply] at hw
      rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec,hbY]
    ext i j
    have h := hu (Pi.single j 1)
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have hy' : Z * Yᴴ = Z := by
    simpa only [conjTranspose_mul,hz.1.eq] using congrArg Matrix.conjTranspose hy
  have hh := haz.mul_mul_conjTranspose_same Y
  rwa [Matrix.mul_sub, Matrix.sub_mul, haY, hy, hy'] at hh

theorem mask_short (hv : IsUnit V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ) :
    let W := shortBlock V a b
    W.PosSemidef ∧ (A-W).PosSemidef ∧
    LinearMap.range W.mulVecLin ≤ LinearMap.range B.mulVecLin ∧
    (∃ t : ℝ, ((Real.exp t : ℂ) • B-W).PosSemidef) ∧
    W.trace.re = pressure (sharedWeight (colMass V) a b) (sharedRatio a b) 0 ∧
    ∀ Z : Sq I, Z.PosSemidef → (A-Z).PosSemidef →
      LinearMap.range Z.mulVecLin ≤ LinearMap.range B.mulVecLin → (W-Z).PosSemidef := by
  obtain ⟨t,hw,hA,hB,ht⟩ := shortBlock_bounds ha hb ea eb
  have hp : B.PosSemidef := by rw [eb]; exact mask_positive V b hb
  exact ⟨hw,hA,range_le_of_scaled_bound hw hp hB,⟨t,hB⟩,ht,fun _ => short_greatest hv hb ea eb⟩

end QuantumCommon