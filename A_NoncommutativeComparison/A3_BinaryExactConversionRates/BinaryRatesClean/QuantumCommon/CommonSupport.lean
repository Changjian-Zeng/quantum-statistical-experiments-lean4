import QuantumCommon.ParallelUpper
import BlockDiagMemory.Basic

/-! Existence of a positive common trace is equivalent to a nonzero
intersection of the two operator ranges. No lower spectral bound is
assumed. The witness on the reverse implication has rank one. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ] {K L : Sq κ}

omit [Fintype κ] [DecidableEq κ] in
private theorem projector_scale_mono (v : κ → ℂ) {x y : ℝ} (h : x ≤ y) :
    LoewnerLE ((x:ℂ) • vecProj v) ((y:ℂ) • vecProj v) := by
  rw [LoewnerLE, ← sub_smul, ← Complex.ofReal_sub]
  exact (vecProj_posSemidef v).smul (by exact_mod_cast (sub_nonneg.mpr h))

theorem positive_common_iff (hk : K.PosSemidef) (hl : L.PosSemidef) :
    (∃ c : ℝ, 0 < c ∧ c ∈ commonTraces K L) ↔
      ∃ v : κ → ℂ, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧
        v ∈ LinearMap.range L.mulVecLin := by
  constructor
  · rintro ⟨_, hp, Z, hz, hK, hL, rfl⟩
    have hex : ∃ w : κ → ℂ, Z *ᵥ w ≠ 0 := by
      by_contra! he
      have he' : Z = 0 := by
        ext i j
        have h := he (Pi.single j 1)
        rw [Matrix.mulVec_single_one] at h
        exact congrFun h i
      simp [he'] at hp
    obtain ⟨w, hw⟩ := hex
    have hr : Z *ᵥ w ∈ LinearMap.range Z.mulVecLin := ⟨w, rfl⟩
    obtain ⟨t, ht, htz⟩ := exists_pos_smul_vecProj_le_of_mem_range hz hr hw
    exact ⟨_, hw, mem_range_of_pos_smul_vecProj_le hk ht (loewnerLE_trans htz hK),
      mem_range_of_pos_smul_vecProj_le hl ht (loewnerLE_trans htz hL)⟩
  · rintro ⟨v, hv, hK, hL⟩
    obtain ⟨x, hx, hX⟩ := exists_pos_smul_vecProj_le_of_mem_range hk hK hv
    obtain ⟨y, hy, hY⟩ := exists_pos_smul_vecProj_le_of_mem_range hl hL hv
    let t := min x y
    have ht : 0 < t := lt_min hx hy
    have hn : 0 < ∑ i, ‖v i‖^2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) _⟩
    refine ⟨t * ∑ i, ‖v i‖^2, mul_pos ht hn, (t:ℂ) • vecProj v,
      (vecProj_posSemidef v).smul (by exact_mod_cast ht.le),
      loewnerLE_trans (projector_scale_mono v (min_le_left x y)) hX,
      loewnerLE_trans (projector_scale_mono v (min_le_right x y)) hY, ?_⟩
    rw [Matrix.trace_smul, vecProj_trace, smul_eq_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Complex.ofReal_re]

end QuantumCommon
