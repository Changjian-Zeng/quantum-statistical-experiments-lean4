import NobExColumns

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T D : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype T] [DecidableEq T]
variable [Nonempty T]

theorem exclusion_minimum (P : T → Sq D)
    (hs : ∀ i, (P i)ᴴ = P i) (hp : ∀ i, P i * P i = P i)
    (hz : ∀ x, (∀ i, P i *ᵥ x = x) → x = 0) :
    ∃ μ : ℝ, (∃ h : (ExclusionMean P).IsHermitian, IsLeast (Set.range h.eigenvalues) μ) ∧
    0 < μ ∧ μ ≤ 1 ∧ μ • (1:Sq D) ≤ ExclusionMean P ∧
    ∀ L l : ℕ, (Fintype.card T:ℝ) * l ≤ μ * L/2 →
    ∃ U : T → Sq (Fin L → D),
      (∀ i, exclusionDomain (P i) L l ≤ LinearMap.ker (U i).mulVecLin) ∧
      (∑ i, (U i)ᴴ * U i) ≤ 1 ∧
      1 - ∑ i, (U i)ᴴ * U i ≤ Real.exp (-μ * L/8) • (1:Sq (Fin L → D)) := by
  have h : (ExclusionMean P).IsHermitian :=
    ((Matrix.posSemidef_sum univ (fun i _ => defect_positive P hs hp i)).smul
      (by positivity : 0 ≤ (Fintype.card T:ℝ)⁻¹)).isHermitian
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ h.eigenvalues Finset.univ_nonempty
  let μ := h.eigenvalues i
  have hmin : IsLeast (Set.range h.eigenvalues) μ := by
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hi j (Finset.mem_univ _)
  have hlo (r : ℝ) : r • (1:Sq D) ≤ ExclusionMean P ↔ ∀ x ∈ spectrum ℝ (ExclusionMean P), r ≤ x := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_le_iff_le_spectrum h.isSelfAdjoint
  have hm : μ • (1:Sq D) ≤ ExclusionMean P := by
    rw [hlo,h.spectrum_real_eq_range_eigenvalues]
    exact fun _ he => hmin.2 he
  obtain ⟨c,hc,_,hb⟩ := exclusion_gap P hs hp hz
  have hpos : 0 < μ := hc.trans_le ((hlo c).mp hb μ (h.eigenvalues_mem_spectrum_real i))
  have hs' : ExclusionMean P ≤ algebraMap ℝ (Sq D) 1 := by
    rw [map_one]
    calc
      _ ≤ (Fintype.card T:ℝ)⁻¹ • ∑ _ : T, (1:Sq D) :=
        smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          sub_le_self _ (projection_positive (hs j) (hp j)).nonneg) (by positivity)
      _ = _ := by
        rw [Finset.sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
          inv_mul_cancel₀ (by positivity : (Fintype.card T:ℝ) ≠ 0),one_smul]
  have hu : μ ≤ 1 := (le_algebraMap_iff_spectrum_le (R := ℝ) h.isSelfAdjoint).mp hs'
    μ (h.eigenvalues_mem_spectrum_real i)
  refine ⟨μ,⟨h,hmin⟩,hpos,hu,hm,?_⟩
  intro L l hl
  obtain ⟨U,hz',hu',hb'⟩ := exclusion_test P hs hp hu hm L l hl
  refine ⟨U,hz',hu',?_⟩
  rw [sub_le_comm]
  rwa [sub_smul,one_smul] at hb'

end NonorthogonalBalancing
