import QuantumCommon.AdaptiveEnds
import QuantumCommon.AdaptiveUnion
import QuantumCommon.AdaptiveLayer

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F]

theorem adaptive_sides (x y : Fin d → F → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (C : ℝ) (hc : 0 < C) (hd : (d : ℝ) ≤ C) :
    let m := overlapSquares x y
    ∃ r s : Fin d → Fin d, (∀ i j, crossSparse m C i j ↔ j < r i) ∧
      (∀ i j, crossSparse m C i j ↔ i < s j) := by
  intro m
  have hm : ∀ i j, 0 ≤ m i j := fun _ _ => sq_nonneg _
  choose r _hr hr using adaptive_first m C hm hc hd (overlap_last x y nx hy)
  have hl (j i : Fin d) (hi : ∀ k, k ≤ i) : 1 ≤ prefixMass (Function.swap m) j i := by
    have h := prefix_full_left (τ := 1) x y hx ny (by norm_num) i j hi
    unfold weakPrefix at h
    rw [one_pow,not_lt] at h
    unfold prefixMass
    rw [Finset.sum_comm]
    exact h
  choose s _hs hs using adaptive_first (Function.swap m) C (fun i j => hm j i) hc hd hl
  refine ⟨r,s,hr,fun i j => ?_⟩
  exact (or_comm.trans (hs j i))

theorem adaptive_two_sums (m : Fin d → Fin d → ℝ) (C : ℝ)
    (p q : Fin d → ℝ) (r s : Fin d → Fin d)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hd : Antitone p) (he : Antitone q)
    (hr : ∀ i j, crossSparse m C i j ↔ j < r i)
    (hs : ∀ i j, crossSparse m C i j ↔ i < s j) :
    let B := ∑ i, ∑ j, min (p i) (q j) * m i j
    (∑ i, min (p i) (q (r i))) ≤ C * B ∧ (∑ j, min (p (s j)) (q j)) ≤ C * B := by
  intro B
  have hr' (i) : ¬ rowSparse m C i (r i) :=
    fun h => (lt_irrefl _) ((hr i (r i)).mp (.inl h))
  have hs' (j) : ¬ rowSparse (Function.swap m) C j (s j) :=
    fun h => (lt_irrefl _) ((hs (s j) j).mp (.inr h))
  refine ⟨adaptive_layer m C p q r hm hc hp hq hd he hr',?_⟩
  have hh := adaptive_layer (Function.swap m) C q p s (fun j i => hm i j) hc hq hp he hd hs'
  unfold B
  rw [Finset.sum_comm]
  simpa only [min_comm, Function.swap] using hh

end QuantumCommon
