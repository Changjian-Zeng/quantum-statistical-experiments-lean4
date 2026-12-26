import QuantumCommon.PrefixApprox
import QuantumCommon.PrefixOrtho

/-! Simultaneous orthogonality to the earlier vectors and to all small overlaps. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ} {τ : ℝ}

theorem prefix_flag (x y : Fin d → F → ℂ)
    (hx : ∑ k, vecProj (x k) = 1) (hy : ∑ k, vecProj (y k) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (ht : τ ^ 2 ≤ 1/4) :
    ∃ a : Fin d → F → ℂ,
      (∀ l i, l < i → star (x l) ⬝ᵥ a i = 0) ∧
      (∀ i j, weakPrefix x y τ i j → star (a i) ⬝ᵥ y j = 0) ∧
      (∀ i, ∑ t, ‖a i t‖ ^ 2 ≤ 1) ∧
      ∀ i, ∑ t, ‖a i t - x i t‖ ^ 2 ≤ 4 * τ ^ 2 := by
  classical
  have hrow (i : Fin d) : ∃ a : F → ℂ, (∀ l, l < i → star (x l) ⬝ᵥ a = 0) ∧
      (∀ j, weakPrefix x y τ i j → star a ⬝ᵥ y j = 0) ∧
      (∑ t, ‖a t‖ ^ 2) ≤ 1 ∧ ∑ t, ‖a t - x i t‖ ^ 2 ≤ 4 * τ ^ 2 := by
    let s := Finset.univ.filter fun j => weakPrefix x y τ i j
    have hs (j) : j ∈ s ↔ weakPrefix x y τ i j := by simp [s]
    let P := ∑ l ∈ Finset.Iio i, vecProj (x l)
    let Q := ∑ j ∈ s, vecProj (y j)
    obtain ⟨hp,hi,hf,hz⟩ := prefix_orthogonal_sum x hx nx (Finset.Iio i)
    obtain ⟨hq,hj,hg,_⟩ := prefix_orthogonal_sum y hy ny s
    have he : P + vecProj (x i) = prefixEffect x i := by
      rw [prefixEffect, ← Finset.insert_Iio, Finset.sum_insert (by simp), add_comm]
    have hl : ((P + vecProj (x i)) * Q).trace.re ≤ τ ^ 2 := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [Q, h, sq_nonneg]
      · have hm := (hs _).mp (s.max'_mem h)
        have hq' : Q = prefixEffect y (s.max' h) := by
          have hs' : s = Finset.Iic (s.max' h) := by
            ext j
            exact ⟨fun hj => Finset.mem_Iic.mpr (s.le_max' j hj),
              fun hj => (hs _).mpr (prefix_down x y τ i j i _ le_rfl (Finset.mem_Iic.mp hj) hm)⟩
          unfold Q prefixEffect
          exact congrArg (fun s => ∑ j ∈ s, vecProj (y j)) hs'
        rw [he, hq', prefix_trace]
        exact le_of_lt hm
    obtain ⟨a,ha,hb,hc,hd⟩ := prefix_approx hp hi hq.isHermitian hj (x i) (nx i)
      (hz i (by simp)) ht hl
    exact ⟨a, fun l h => ha _ (hf l (Finset.mem_Iio.mpr h)),
      fun j h => hb _ (hg j ((hs j).mpr h)), hc, hd⟩
  choose a ha hb hc hd using hrow
  exact ⟨a, fun l i => ha i l, hb, hc, hd⟩

end QuantumCommon
