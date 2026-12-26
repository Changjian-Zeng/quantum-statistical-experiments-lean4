import QuantumCommon.PrefixFrame

/-! Downward closure and the first large overlap in a row or column. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {d : ℕ}

def weakPrefix (x y : Fin d → F → ℂ) (τ : ℝ) (i j : Fin d) : Prop :=
  (∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, ‖star (x k) ⬝ᵥ y l‖ ^ 2) < τ^2

theorem prefix_down (x y : Fin d → F → ℂ) (τ : ℝ) (i j p q : Fin d)
    (hip : i ≤ p) (hjq : j ≤ q) (h : weakPrefix x y τ p q) : weakPrefix x y τ i j := by
  unfold weakPrefix at h ⊢
  refine lt_of_le_of_lt ?_ h
  refine le_trans (b := ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic q,
    ‖star (x k) ⬝ᵥ y l‖ ^ 2) ?_ ?_
  · refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hjq)
      fun _ _ _ => sq_nonneg _
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hip)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem prefix_swap (x y : Fin d → F → ℂ) (τ : ℝ) (i j : Fin d) :
    weakPrefix x y τ i j ↔ weakPrefix y x τ j i := by
  unfold weakPrefix
  rw [← prefix_trace, ← prefix_trace, Matrix.trace_mul_comm]

variable [DecidableEq F] {τ : ℝ}

theorem prefix_full_right (x y : Fin d → F → ℂ)
    (hx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (hy : ∑ k, vecProj (y k) = 1)
    (ht : τ^2 ≤ 1) (i j : Fin d) (hj : ∀ k, k ≤ j) : ¬ weakPrefix x y τ i j := by
  have hf : Finset.Iic j = Finset.univ := by ext k; simp [hj]
  have hu : prefixEffect y j = 1 := by rw [prefixEffect, hf, hy]
  have hh (k : Fin d) : (vecProj (x k)).trace.re = 1 := by
    rw [vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re, hx]
  unfold weakPrefix
  rw [← prefix_trace, hu, Matrix.mul_one, not_lt, prefixEffect, Matrix.trace_sum,
    Complex.re_sum]
  refine ht.trans ?_
  calc
    _ = (vecProj (x i)).trace.re := (hh i).symm
    _ ≤ _ := Finset.single_le_sum (f := fun k => (vecProj (x k)).trace.re)
      (s := Finset.Iic i) (fun k _ => by rw [hh]; norm_num)
      (Finset.mem_Iic.mpr le_rfl)

theorem prefix_full_left (x y : Fin d → F → ℂ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∀ j, ∑ t, ‖y j t‖ ^ 2 = 1)
    (ht : τ^2 ≤ 1) (i j : Fin d) (hi : ∀ k, k ≤ i) : ¬ weakPrefix x y τ i j :=
  fun h => prefix_full_right y x hy hx ht j i hi ((prefix_swap x y τ i j).mp h)

theorem prefix_first (x y : Fin d → F → ℂ)
    (hx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (hy : ∑ k, vecProj (y k) = 1)
    (ht : τ^2 ≤ 1) (i : Fin d) :
    ∃ j, ¬ weakPrefix x y τ i j ∧ ∀ l, weakPrefix x y τ i l ↔ l < j := by
  classical
  let S := Finset.univ.filter fun j => ¬ weakPrefix x y τ i j
  have hS (j) : j ∈ S ↔ ¬ weakPrefix x y τ i j := by simp [S]
  have hi : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hs : S.Nonempty := ⟨Finset.univ.max' hi, (hS _).mpr
    (prefix_full_right x y hx hy ht i _ fun k => Finset.le_max' _ k (Finset.mem_univ k))⟩
  have hj := (hS _).mp (S.min'_mem hs)
  refine ⟨S.min' hs, hj, fun l => ⟨fun hw => ?_, fun hl => ?_⟩⟩
  · exact lt_of_not_ge fun h => hj (prefix_down x y τ i _ i l le_rfl h hw)
  · by_contra h
    exact hl.not_ge (Finset.min'_le S l ((hS l).mpr h))

theorem prefix_first_left (x y : Fin d → F → ℂ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∀ j, ∑ t, ‖y j t‖ ^ 2 = 1)
    (ht : τ^2 ≤ 1) (j : Fin d) :
    ∃ i, ¬ weakPrefix x y τ i j ∧ ∀ l, weakPrefix x y τ l j ↔ l < i := by
  obtain ⟨i,hi,h⟩ := prefix_first y x hy hx ht j
  exact ⟨i, fun h' => hi ((prefix_swap x y τ i j).mp h'),
    fun l => (prefix_swap x y τ l j).trans (h l)⟩

end QuantumCommon
