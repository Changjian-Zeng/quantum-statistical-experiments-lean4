import QuantumCommon.PairedBranch

/-! A common classical auxiliary whose flags are ordered pairs of labels. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {h : ℕ}

private def pairFlagSet (i : Fin h) : Finset (Fin (h*h)) :=
  Finset.univ.filter fun j =>
    ((finProdFinEquiv (m := h) (n := h)).symm j).1 = i ∨
    ((finProdFinEquiv (m := h) (n := h)).symm j).2 = i

def pairFlag (i : Fin h) (j : Fin (h*h)) : ℂ :=
  if j ∈ pairFlagSet i then Complex.ofReal (((pairFlagSet i).card : ℝ)⁻¹) else 0

private theorem pair_flag_card (i : Fin h) : 0 < ((pairFlagSet i).card : ℝ) := by
  have he : (pairFlagSet i).Nonempty := ⟨finProdFinEquiv (i,i), by
    simp only [pairFlagSet, Finset.mem_filter, Equiv.symm_apply_apply]
    simp⟩
  exact_mod_cast Finset.card_pos.mpr he

private theorem pair_flag_pos (i : Fin h) (j : Fin (h*h)) (hj : j ∈ pairFlagSet i) :
    0 < pairFlag i j := by
  rw [pairFlag, ite_eq_left hj]
  exact Complex.pos_iff.mpr ⟨inv_pos.mpr (pair_flag_card i), rfl⟩

private theorem pair_flag_trace (i : Fin h) : (diagonal (pairFlag i)).trace = 1 := by
  have hs : Finset.univ.filter (fun j => j ∈ pairFlagSet i) = pairFlagSet i := by
    ext j
    simp
  rw [trace_diagonal]
  unfold pairFlag
  rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul]
  have he := congrArg Complex.ofReal (mul_inv_cancel₀ (pair_flag_card i).ne')
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one] using he

theorem pairFlag_nonneg [NeZero h] (i : Fin h) (j : Fin (h*h)) : 0 ≤ pairFlag i j := by
  by_cases hj : j ∈ pairFlagSet i
  · exact (pair_flag_pos i j hj).le
  · simp [pairFlag, hj]

theorem pairFlag_valid [NeZero h] :
    QuantumCat.IsPairwiseNonOrthogonal (fun i : Fin h => Matrix.diagonal (pairFlag i)) := by
  refine ⟨Nat.mul_pos (NeZero.pos h) (NeZero.pos h), ?_, ?_⟩
  · intro i
    exact ⟨(zero_psd_iff _).mpr (PosSemidef.diagonal (pairFlag_nonneg i)), pair_flag_trace i⟩
  · intro i j
    rw [diagonal_mul_diagonal, trace_diagonal]
    apply (Complex.pos_iff.mp ?_).1
    refine Finset.sum_pos' (fun t _ => mul_nonneg (pairFlag_nonneg i t)
      (pairFlag_nonneg j t)) ⟨finProdFinEquiv (i,j), Finset.mem_univ _, ?_⟩
    exact mul_pos (pair_flag_pos _ _ (by
      simp only [pairFlagSet, Finset.mem_filter, Equiv.symm_apply_apply]
      simp))
      (pair_flag_pos _ _ (by
      simp only [pairFlagSet, Finset.mem_filter, Equiv.symm_apply_apply]
      simp))

theorem pairFlag_cover [NeZero h] (j : Fin (h*h)) :
    ∃ f : Fin 2 → Fin h, ∀ i, pairFlag i j ≠ 0 → ∃ t, f t = i := by
  let p := (finProdFinEquiv (m := h) (n := h)).symm j
  refine ⟨![p.1, p.2], ?_⟩
  intro i hi
  have hj : j ∈ pairFlagSet i := by
    by_contra hn
    exact hi (by simp [pairFlag, hn])
  rcases (Finset.mem_filter.mp hj).2 with hx | hx
  · exact ⟨0, hx⟩
  · exact ⟨1, hx⟩

end QuantumCommon
