import QuantumCommon.Reuse

/-! Faithfulness implies pairwise overlap. A noncommuting binary example
distinguishes the classes of admissible auxiliaries. This distinction
alone does not separate their achievable conversions. -/
noncomputable section
namespace QuantumCommon
open BlockDiagMemory Matrix
open scoped ComplexOrder MatrixOrder

theorem faithful_overlap {c : ℕ} {A B : Matrix (Fin c) (Fin c) ℂ}
    (ha : IsFaithfulState A) (hb : IsQuantumState B) : 0 < (A * B).trace.re := by
  let S := CFC.sqrt B
  have hs : S * S = B := CFC.sqrt_mul_sqrt_self B hb.1.nonneg
  have hadj : Sᴴ = S := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hex : ∃ j : Fin c, (fun i => S i j) ≠ 0 := by
    by_contra! h
    have hz : S = 0 := by
      ext i j
      exact congrFun (h j) i
    have ht := hb.2
    rw [← hs, hz, Matrix.zero_mul, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have he : (A * B).trace = (Sᴴ * (A * S)).trace := by
    rw [hadj, Matrix.trace_mul_comm S, Matrix.mul_assoc, hs]
  rw [he, Matrix.trace, Complex.re_sum]
  change 0 < ∑ j : Fin c, (star (fun i => S i j) ⬝ᵥ (A *ᵥ fun i => S i j)).re
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun k _ => ha.1.posSemidef.re_dotProduct_nonneg _)
    ⟨j, Finset.mem_univ j, ha.1.re_dotProduct_pos hj⟩

theorem faithful_aux_pairwise {h c : ℕ} {K : Fin h → Matrix (Fin c) (Fin c) ℂ}
    (hk : FaithfulAux K) : PairwiseAux K :=
  ⟨hk.1, fun i => (hk.2 i).isQuantumState,
    fun i j => faithful_overlap (hk.2 i) (hk.2 j).isQuantumState⟩

private def row (i : Fin 2) : Fin 2 → ℂ :=
  if i = 0 then ![1, 0] else ![3/5, 4/5]

theorem pairwise_singular_noncommuting :
    ∃ K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, PairwiseAux K ∧ ¬ FaithfulAux K ∧
      K 0 * K 1 ≠ K 1 * K 0 := by
  let K := fun i => vecProj (row i)
  refine ⟨K, ⟨by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine ⟨vecProj_posSemidef _, ?_⟩
    fin_cases i <;>
      norm_num [K, row, vecProj_apply, trace, diag, Fin.sum_univ_two, RCLike.star_def, map_ofNat]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, row, vecProj_apply, trace, diag, Fin.sum_univ_two, Matrix.mul_apply,
        RCLike.star_def, map_ofNat]
  · intro h
    have hv : (![0, 1] : Fin 2 → ℂ) ≠ 0 := by
      intro he
      simpa using congrFun he 1
    have ht := (h.2 0).1.re_dotProduct_pos hv
    norm_num [K, row, vecProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ht
  · intro h
    have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
    norm_num [K, row, vecProj_apply, Fin.sum_univ_two, Matrix.mul_apply, RCLike.star_def, map_ofNat] at he

theorem pairwise_not_faithful :
    ∃ K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, PairwiseAux K ∧ ¬ FaithfulAux K ∧ K 0 ≠ K 1 := by
  obtain ⟨K, hp, hn, hnc⟩ := pairwise_singular_noncommuting
  exact ⟨K, hp, hn, fun h => hnc (by rw [h])⟩

end QuantumCommon
