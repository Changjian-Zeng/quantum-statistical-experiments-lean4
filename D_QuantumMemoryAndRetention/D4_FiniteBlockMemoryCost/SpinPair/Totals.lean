import Decay

noncomputable section
namespace GroupWidth
open Finset GroupSampling GroupDifference

variable {m n p : ℕ} {c d N r ε : ℝ}

theorem load_bound {I G : Type} [Fintype I] [DecidableEq G] (g : I → G) (a : I → ℝ)
    (k : G) {t : ℝ} (ht : 0 ≤ t) (b : ∀ i, g i = k → a i ≤ t) :
    load g a k ≤ t := by
  unfold load
  dsimp only
  split
  · exact sup'_le _ _ (fun i hi => b i (mem_filter.mp hi).2)
  exact ht

theorem segment_sum (a : Fin p) {f : Fin m → ℝ} (hr : 1/2 ≤ r)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N)
    (cap : ∀ i, f i ≤ r) (axis : ∀ i, f i ≤ Real.exp (-(c*d*Real.sqrt (i.val/N)))) :
    ∑ k, load (segment m a) (fun i => f i/r) k ≤ 3 + 2 / step c d N p := by
  have hp := Nat.zero_lt_of_lt a.isLt
  have hr' : 0 < r := by linarith
  have hs := step_pos hc hd hn hp
  have first : load (segment m a) (fun i => f i/r) 0 ≤ 1 :=
    load_bound _ _ _ zero_le_one (fun i _ => (div_le_one hr').mpr (cap i))
  have next (j : Fin m) :
      load (segment m a) (fun i => f i/r) j.succ ≤ 2 * majorant (step c d N p) j := by
    have h0 : 0 ≤ majorant (step c d N p) j := majorant_nonneg _
    refine load_bound _ _ _ (by positivity) (fun i hi => (div_le_iff₀ hr').mpr ?_)
    refine ((axis i).trans (decay_bound hc hd hn hp (segment_step a i j hi))).trans ?_
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hr)]
  rw [Fin.sum_univ_succ]
  refine (add_le_add first (sum_le_sum (fun j _ => next j))).trans ?_
  rw [← mul_sum]
  have b := majorant_bound hs m
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b]

variable {D : Type} [Fintype D] [Nonempty D]

theorem segment_width (a : D → Fin p) {f : Fin m → ℝ} (hr : 1/2 ≤ r)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N)
    (cap : ∀ i, f i ≤ r) (axis : ∀ i, f i ≤ Real.exp (-(c*d*Real.sqrt (i.val/N)))) :
    (width (fun z => segment m (a z)) (fun i => f i/r) : ℝ) ≤ 4 + 2 / step c d N p := by
  have hp := Nat.zero_lt_of_lt (a (Classical.arbitrary D)).isLt
  have hs := step_pos hc hd hn hp
  have b : width (fun z => segment m (a z)) (fun i => f i/r) ≤ ⌈3 + 2 / step c d N p⌉₊ := by
    apply Nat.ceil_mono
    exact sup'_le _ _ (fun z _ => segment_sum (a z) hr hc hd hn cap axis)
  have e := Nat.ceil_lt_add_one (show 0 ≤ 3 + 2 / step c d N p by positivity)
  exact (Nat.cast_le.mpr b).trans (by linarith)

theorem cubic_bound (hc : 0 < c) (hd : 0 < d) (hn : 0 < N)
    (he : 0 < ε) (hp : ε*d ≤ p) :
    8 + 4 / step c d N p ≤ (8 + 32/(c^2*ε)) * (1+N/d^3) := by
  have b : 0 < (p : ℝ) := (mul_pos he hd).trans_le hp
  calc
    _ = 8 + (32*N) / ((c*d)^2*p) := by unfold step; field_simp; ring
    _ ≤ 8 + (32*N) / ((c*d)^2*(ε*d)) := by gcongr
    _ = 8 + 32/(c^2*ε)*(N/d^3) := by field_simp
    _ ≤ _ := by linarith [show 0 < N/d^3 by positivity,show 0 < 32/(c^2*ε) by positivity]

theorem corner_estimate [NeZero m] [NeZero n] (a b : D → Fin p) {R : Fin m → Fin n → ℝ}
    (mix : ∀ i j, 0 ≤ mixed R i j) (hr : 1/2 ≤ r) (cap : R 0 0 ≤ r)
    (hc : 0 < c) (hd : 0 < d) (hn : 0 < N) (he : 0 < ε) (hp : ε*d ≤ p)
    (row : ∀ i, R i 0 ≤ Real.exp (-(c*d*Real.sqrt (i.val/N))))
    (col : ∀ j, R 0 j ≤ Real.exp (-(c*d*Real.sqrt (j.val/N)))) :
    (cornerWidth (fun z => segment m (a z)) (fun z => segment n (b z)) R r : ℝ) ≤
      (8 + 32/(c^2*ε)) * (1+N/d^3) := by
  have l := segment_width a hr hc hd hn
    (f := fun i => R i 0) (fun i => (piece_antitone mix (Fin.zero_le i) le_rfl).trans cap) row
  have s := segment_width b hr hc hd hn
    (f := fun j => R 0 j) (fun j => (piece_antitone mix le_rfl (Fin.zero_le j)).trans cap) col
  rw [cornerWidth,Nat.cast_add]
  exact (add_le_add l s).trans (le_trans (le_of_eq (by ring)) (cubic_bound hc hd hn he hp))

end GroupWidth
