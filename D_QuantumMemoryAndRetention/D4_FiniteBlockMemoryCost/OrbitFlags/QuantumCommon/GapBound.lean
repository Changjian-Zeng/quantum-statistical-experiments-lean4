import QuantumCommon.GapEnd
import QuantumCommon.GapCut

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
    {w z : E → ℝ} {v : E → E → ℂ} {i j : E} {δ e L : ℝ}

theorem gap_threshold {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (he' : e ≤ 1) (hL : 0 ≤ L)
    (h : (n:ℝ) * c * d ^ 2 < 4 * (24*(k:ℝ) * ((L+8)/e + d)) ^ 2) :
    (n:ℝ) * e^2 ≤ (4 * 24^2 * (8+d)^2 / (c*d^2)) * k^2 * (L+1)^2 := by
  have h' := mul_le_mul_of_nonneg_right h.le (sq_nonneg e)
  rw [mul_assoc (4:ℝ),← mul_pow, mul_assoc (24*(k:ℝ)),add_mul,
    div_mul_cancel₀ _ he.ne'] at h'
  have ht : L + 8 + d * e ≤ (8 + d) * (L + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left he' hd.le, mul_nonneg hd.le hL]
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 24*(k:ℝ))) 2) (by norm_num))
  field_simp
  nlinarith [h'']

variable {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}


theorem gap_bound [NeZero r]
    (hA : ∀ i, (A i).PosDef)
    (hne : A 0 * A 1 ≠ A 1 * A 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n m t : ℕ} [NeZero t] {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ},
      (∀ i, (B i).PosDef) → sharedFactor k n m A B →
      ∀ s : ℝ, 0 < s → s < 1 →
        let L := profileLoss (A 0) (A 1) (B 0) (B 1) n m s
        0 < k ∧ 0 ≤ L ∧ (n:ℝ) * (min s (1-s))^2 ≤ C * k^2 * (L+1)^2 := by
  obtain ⟨v,w,z,hv⟩ := pure_labels_exist (hA 0) (hA 1)
  obtain ⟨i,j,hz,ho⟩ := hv.2.2.2.2.2 hne
  obtain ⟨δ,hδ,hp⟩ := gap_weight_floor w z hv.2.1
  let c := δ * ‖star (v i) ⬝ᵥ v j‖ ^ 2 / 4
  let d := |z i - z j|
  have hc : 0 < c := by
    have := norm_pos_iff.mpr ho
    unfold c
    positivity
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hz)
  refine ⟨4 * 24^2 * (8+d)^2 / (c*d^2),by positivity,?_⟩
  intro k n m t _ B hB h s hs ht
  have hi : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,ht.le⟩
  obtain ⟨b,hb,W,hW,Φ,hk,hh⟩ := h
  let _ : NeZero b := ⟨hb.ne'⟩
  have htr := gap_word_trial Φ (hA 0) (hA 1) (hB 0) (hB 1) (hW 0) (hW 1)
    (hh 0) (hh 1) hk hv hs ht
  have hcomp := gap_compare Φ (hA 0) (hA 1) (hB 0) (hB 1) (hW 0) (hW 1)
    (hh 0) (hh 1) hi
  have hL := profile_loss_nonneg (hA 0) (hA 1) (hB 0) (hB 1) hi hcomp
  have ht' := tilted_law (hA 0) (hA 1) hv hi
  have hu (x) : δ ≤ tiltedLaw w z s (commonProfile (A 0) (A 1) s) x := by
    unfold tiltedLaw
    rw [← hv.2.2.2.2.1 s hi]
    exact hp s hi x
  have he := lt_min hs (sub_pos.mpr ht)
  have hx := gap_cut (fun i => (ht'.1 i).le) ht'.2 hv.1 hδ (hu i) (hu j) hz ho he hL htr
  exact ⟨hx.1,hL,gap_threshold hc hd he ((min_le_left _ _).trans ht.le) hL hx.2⟩

end QuantumCommon
