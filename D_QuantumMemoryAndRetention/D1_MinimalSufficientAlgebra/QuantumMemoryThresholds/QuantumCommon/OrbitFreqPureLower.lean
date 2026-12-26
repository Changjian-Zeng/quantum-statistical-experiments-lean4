import QuantumCommon.OrbitFreqPure
import QuantumCommon.KrausRange
import QuantumCommon.DensitySupport

/-! One Kraus branch must preserve both nonorthogonal pure directions. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem pure_row_range (v : ι → ℂ) :
    LinearMap.range (vecProj v).mulVecLin = Submodule.span ℂ {v} := by
  classical
  simpa using finite_support_sum ({v} : Finset (ι → ℂ))

private theorem pure_joint_branch (Φ : CPTPMap ι ι) (x : Fin 2 → ι → ℂ)
    (ho : star (x 0) ⬝ᵥ x 1 ≠ 0) :
    ∃ j, ∀ i, Φ.kraus j *ᵥ x i ≠ 0 := by
  by_contra! h
  apply ho
  rw [← Matrix.one_mulVec (x 1),← Φ.trace_preserving, Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Matrix.mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec]
  obtain ⟨i,hi⟩ := h j
  fin_cases i
  · change Φ.kraus j *ᵥ x 0 = 0 at hi
    rw [hi,star_zero,zero_dotProduct]
  · change Φ.kraus j *ᵥ x 1 = 0 at hi
    rw [hi,dotProduct_zero]

theorem pure_pair_memory_lower [Nonempty ι] {k : ℕ} (x : Fin 2 → ι → ℂ)
    (hi : LinearIndependent ℂ x) (ho : star (x 0) ⬝ᵥ x 1 ≠ 0)
    (h : ViaMemory k (fun i => vecProj (x i)) (fun i => vecProj (x i))) :
    2 ≤ k := by
  obtain ⟨Φ,hr,hf⟩ := (memory_rank_iff _ _ _).mp h
  obtain ⟨j,hj⟩ := pure_joint_branch Φ x ho
  have hm (i : Fin 2) : x i ∈ LinearMap.range (Φ.kraus j).mulVecLin := by
    have hx : x i ∈ LinearMap.range (vecProj (x i)).mulVecLin := by
      rw [pure_row_range]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hv := kraus_mem_range Φ (vecProj_posSemidef (x i)) j hx
    rw [hf i,pure_row_range] at hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    have hn : c ≠ 0 := by
      rintro rfl
      exact hj i (hc.symm.trans (zero_smul _ _))
    have ht : c • x i ∈ LinearMap.range (Φ.kraus j).mulVecLin := ⟨x i,hc.symm⟩
    simpa only [inv_smul_smul₀ hn] using
      (LinearMap.range (Φ.kraus j).mulVecLin).smul_mem c⁻¹ ht
  let v : Fin 2 → LinearMap.range (Φ.kraus j).mulVecLin := fun i => ⟨x i,hm i⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (LinearMap.range (Φ.kraus j).mulVecLin).subtype hi
  have hdim := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact hdim.trans (hr j)

end QuantumCommon
