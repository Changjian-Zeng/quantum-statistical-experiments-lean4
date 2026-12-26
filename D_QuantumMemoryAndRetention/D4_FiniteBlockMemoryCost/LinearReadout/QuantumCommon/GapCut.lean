import QuantumCommon.GapDecay
import QuantumCommon.GapChord
import QuantumCommon.GapWindows

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ} {i j : E} {δ e L : ℝ}

theorem gap_small_tail (he : 0 < e) (L : ℝ) :
    8 * exp 2 * exp (L - e * ((L + 8) / e)) < 1 / 2 := by
  rw [mul_assoc,← exp_add,mul_div_cancel₀ _ he.ne',
    show 2 + (L - (L + 8)) = -(6:ℝ) by ring, exp_neg, ← div_eq_mul_inv]
  have hh : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hg := pow_le_pow_left₀ (by norm_num) hh 6
  rw [← exp_nat_mul] at hg
  norm_num at hg
  exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith)

theorem gap_cut
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hv : ∀ i, ∑ t, ‖v i t‖ ^ 2 = 1)
    (hd : 0 < δ) (hi : δ ≤ w i) (hj : δ ≤ w j)
    (hz : z i ≠ z j) (ho : star (v i) ⬝ᵥ v j ≠ 0)
    (he : 0 < e) (hL : 0 ≤ L)
    (h : trial k (@gapWord E n v) (@gapWordWeight E n w) (@gapWordSlope E n z) e L) :
    0 < k ∧
    (n : ℝ) * (δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4) * |z i-z j| ^ 2 <
      4 * (24 * (k : ℝ) * ((L+8)/e + |z i-z j|)) ^ 2 := by
  obtain ⟨J,f,D,C,hD,hS,hC,hB⟩ := h
  let H := (L + 8)/e
  have hH : 0 ≤ H := by unfold H; positivity
  have hl := (hB H).trans_lt (gap_small_tail he L)
  obtain ⟨hp,hp'⟩ := read_word_mass hD hS hw ht hv
  have hk : 0 < k := by
    by_contra! h0
    have hc (j : J) := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((hC j).trans h0))
    simp only [trialError, missed,hc,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,
      Finset.filter_true] at hl
    change (∑ t, ∑ q, readWord w v D t q) < 1 / 2 at hl
    rw [hp'] at hl
    norm_num at hl
  refine ⟨hk,?_⟩
  by_contra! hn
  let N := 24*k
  have hN : 0 < N := by unfold N; omega
  have hNr : (N : ℝ) = 24 * (k : ℝ) := by simp [N]
  have hd' := abs_pos.mpr (sub_ne_zero.mpr hz)
  let u : ℝ := 1 / ((N:ℝ) * (H + |z i - z j|))
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : (N : ℝ) * u * H ≤ 1 := by
    unfold u
    field_simp
    nlinarith
  have hne : i ≠ j := fun h => hz (congrArg z h)
  have ho' := norm_pos_iff.mpr ho
  have hc : 0 < δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4 := by positivity
  have hn' : 4 * ((N:ℝ) * (H + |z i-z j|)) ^ 2 ≤
      (n:ℝ) * (δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4) * |z i-z j| ^ 2 := by
    rw [hNr]
    exact hn
  apply hl.not_ge
  apply gap_windows C hC hp hp' hH hu hu' hN (le_refl _) (x := gapWordSlope z)
  intro a ha b hb
  exact (gap_decay hD hS hw ht hv hne hd.le hi hj z _).trans
    (gap_chord hz hc hH hN hn' a ha b hb)

end QuantumCommon
