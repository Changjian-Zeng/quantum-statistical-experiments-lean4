import QuantumCommon.AdaptiveDefs
import QuantumCommon.PrefixOrder

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def overlapSquares [Fintype F] (x y : Fin d → F → ℂ) (i j : Fin d) : ℝ :=
  ‖star (x i) ⬝ᵥ y j‖ ^ 2

theorem sparse_prefix (m : Fin d → Fin d → ℝ) (C : ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C)
    (i j : Fin d) (h : rowSparse m C i j) : C * prefixMass m i j < d := by
  obtain ⟨r,hr,h⟩ := h
  have hb : (Finset.Icc i r).card ≤ d := by
    simpa using (Finset.card_le_univ (Finset.Icc i r))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (prefix_mass_mono m hm i j r j hr le_rfl) hc.le) (lt_of_lt_of_le h (by exact_mod_cast hb))

theorem adaptive_first (m : Fin d → Fin d → ℝ) (C : ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) (hd : (d : ℝ) ≤ C)
    (hf : ∀ i j, (∀ l, l ≤ j) → 1 ≤ prefixMass m i j) (i : Fin d) :
    ∃ j, ¬ crossSparse m C i j ∧ ∀ l, crossSparse m C i l ↔ l < j := by
  classical
  have hlast (j : Fin d) (hj : ∀ l, l ≤ j) : ¬ crossSparse m C i j := by
    have hb : (d:ℝ) ≤ C * prefixMass m i j :=
      hd.trans (le_mul_of_one_le_right hc.le (hf i j hj))
    rintro (h|h)
    · exact hb.not_gt (sparse_prefix m C hm hc i j h)
    · have ht := sparse_prefix (Function.swap m) C (fun a b => hm b a) hc j i h
      have he : prefixMass (Function.swap m) j i = prefixMass m i j := by
        unfold prefixMass
        rw [Finset.sum_comm]
      rw [he] at ht
      exact hb.not_gt ht
  let S := Finset.univ.filter fun j => ¬ crossSparse m C i j
  have hS (j) : j ∈ S ↔ ¬ crossSparse m C i j := by simp [S]
  have hU : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hs : S.Nonempty := ⟨Finset.univ.max' hU, (hS _).mpr
    (hlast _ fun k => Finset.le_max' _ k (Finset.mem_univ k))⟩
  have hj := (hS _).mp (S.min'_mem hs)
  refine ⟨S.min' hs, hj, fun l => ⟨fun hw => ?_, fun hl => ?_⟩⟩
  · exact lt_of_not_ge fun h => hj (cross_sparse_down m C hm hc i _ i l le_rfl h hw)
  · by_contra h
    exact hl.not_ge (Finset.min'_le S l ((hS l).mpr h))

theorem overlap_last [Fintype F] [DecidableEq F] (x y : Fin d → F → ℂ)
    (hx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (hy : ∑ k, vecProj (y k) = 1)
    (i j : Fin d) (hj : ∀ k, k ≤ j) : 1 ≤ prefixMass (overlapSquares x y) i j := by
  have h := prefix_full_right (τ := 1) x y hx hy (by norm_num) i j hj
  unfold weakPrefix at h
  rw [one_pow,not_lt] at h
  exact h

end QuantumCommon
