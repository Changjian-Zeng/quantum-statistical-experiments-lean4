import QuantumCommon.MaskCompare
import QuantumCommon.ScaleBlock
import Diag

/-! Spectral projections and uniform relative bounds on finite supports. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A V : Sq I}

omit [DecidableEq I] in
theorem sector_uniform (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) : ∃ t : ℝ, ∀ i, p i ≤ Real.exp t * q i := by
  let r i := p i / q i
  have hr : ∀ i ∈ Finset.univ, 0 ≤ r i := fun i _ => div_nonneg (hp i) (hq i)
  have hsum := Finset.sum_nonneg hr
  refine ⟨Real.log (1 + ∑ i, r i), fun i => ?_⟩
  rcases (hp i).eq_or_lt with hi | hi
  · rw [← hi]
    exact mul_nonneg (Real.exp_pos _).le (hq i)
  · rw [Real.exp_log (by linarith), ← div_le_iff₀ (hs i hi)]
    exact (Finset.single_le_sum hr (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

def sectorDiag (V : Sq I) (f : I → ℝ) := V * realDiag f * Vᴴ

theorem sector_diag_mul (hv : Vᴴ * V = 1) (f g : I → ℝ) :
    sectorDiag V f * sectorDiag V g = sectorDiag V (fun i => f i * g i) := by
  unfold sectorDiag
  rw [← realDiag_mul f g]
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V, hv, Matrix.mul_one]

theorem sector_diag_smul (V : Sq I) (r : ℝ) (f : I → ℝ) :
    (r : ℂ) • sectorDiag V f = sectorDiag V (fun i => r * f i) := by
  unfold sectorDiag realDiag
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  simp only [Complex.ofReal_mul]
  rfl

theorem sector_data (ha : A.PosSemidef) :
    ∃ (V : Sq I) (f : I → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i, 0 ≤ f i) ∧ A = sectorDiag V f :=
  ⟨ha.1.eigenvectorUnitary, ha.1.eigenvalues,
    Unitary.coe_star_mul_self ha.1.eigenvectorUnitary,
    Unitary.coe_mul_star_self ha.1.eigenvectorUnitary,
    ha.eigenvalues_nonneg, spec_eq ha.1⟩

theorem sector_support (ha : A.PosSemidef) :
    ∃ (E : Sq I) (t s : ℝ), E.PosSemidef ∧ E*E=E ∧ E*A=A ∧
      (tiltRow A t-E).PosSemidef ∧ (tiltRow E s-A).PosSemidef := by
  obtain ⟨V,f,hv,_,hf,ea⟩ := sector_data ha
  let e i : ℝ := if 0 < f i then 1 else 0
  have he (i) : 0 ≤ e i := by unfold e; split <;> norm_num
  have hes (i) : 0 < e i ↔ 0 < f i := by by_cases h : 0 < f i <;> simp [e,h]
  obtain ⟨t,ht⟩ := sector_uniform e f he hf fun i => (hes i).mp
  obtain ⟨s,hs⟩ := sector_uniform f e hf he fun i => (hes i).mpr
  refine ⟨sectorDiag V e, t, s, mask_positive V e he, ?_, ?_, ?_, ?_⟩
  · rw [sector_diag_mul hv, show (fun i => e i * e i) = e by
      funext i; unfold e; split <;> simp]
  · rw [ea, sector_diag_mul hv, show (fun i => e i * f i) = f by
      funext i
      rcases (hf i).eq_or_lt with hi | hi
      · simp [← hi]
      · simp [e,hi]]
  · rw [ea, tiltRow, sector_diag_smul]
    exact mask_difference V _ e ht
  · rw [ea, tiltRow, sector_diag_smul]
    exact mask_difference V _ f hs

end QuantumCommon
