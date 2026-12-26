import QuantumCommon.TargetColumns

/-! Weighted trace estimates for the actual output state. -/
namespace QuantumCommon
open Matrix

variable {m : ℕ} (W : Matrix (spinSpace m) (spinSpace m) ℂ) (hW : Wᴴ * W = 1)
    (g : Fin (m/2+1) → ℝ) (n : ℕ) {p t l A ε : ℝ}

include hW

theorem target_weighted_columns (H : ℝ → Prop) [DecidablePred H]
    (P : Matrix (spinSpace m) (spinSpace m) ℂ)
    (hp : 0 < p) (hq : p < 1/2) (hm : 0 < m)
    (hg : ∀ b, 0 ≤ g b) (hgA : ∑ b, g b ≤ A)
    (ht : ∀ x, H x → t+l ≤ x)
    (hc : ∀ b, P * (W * spinSeat m b) =
      (W * spinSeat m b) * diagonal (fun i : Fin (m-2*b.val+1) =>
        if i.val ∈ targetSlots p m H b then (1 : ℂ) else 0)) :
    Real.sqrt n * Real.exp t *
      ((∑ b, g b * (P *
        (targetProj W b * (W * spinRecord p m * Wᴴ) * (targetProj W b)ᴴ)).trace.re) + ε) ≤
      Real.sqrt n / Real.sqrt m * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt n * Real.exp t * ε := by
  refine spin_target_columns (n := m) Fin.val (targetSlots p m H) g
    (fun b => W * spinSeat m b) (targetProj W) (W * spinRecord p m * Wᴴ) n hp hq hm
    (fun b => by omega) ?_ ?_ hg hgA (target_unit W hW) (target_block W hW p) (fun _ => P) hc
  · exact fun b i hi => ((target_slots_mem p H b i).mp hi).1
  · exact fun b i hi => ht _ ((target_slots_mem p H b i).mp hi).2

theorem target_weighted_tail
    (hp : 0 < p) (hq : p < 1/2) (hm : 0 < m)
    (hg : ∀ b, 0 ≤ g b) (hgA : ∑ b, g b ≤ A) :
    Real.sqrt n * Real.exp t *
      ((∑ b, g b * ((1 - waveBelow W (targetEnergy p m) (t+l)) *
        (targetProj W b * (W * spinRecord p m * Wᴴ) * (targetProj W b)ᴴ)).trace.re) + ε) ≤
      Real.sqrt n / Real.sqrt m * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt n * Real.exp t * ε :=
  target_weighted_columns W hW g n (fun x => t+l < x) _ hp hq hm hg hgA
    (fun _ hx => hx.le) (fun b => target_above W hW p b (t+l))

theorem target_weighted_band (z : ℝ)
    (hp : 0 < p) (hq : p < 1/2) (hm : 0 < m)
    (hg : ∀ b, 0 ≤ g b) (hgA : ∑ b, g b ≤ A) :
    Real.sqrt n * Real.exp t *
      ((∑ b, g b * (waveBand W (targetEnergy p m) (t+l) z *
        (targetProj W b * (W * spinRecord p m * Wᴴ) * (targetProj W b)ᴴ)).trace.re) + ε) ≤
      Real.sqrt n / Real.sqrt m * (A * Real.exp (-l) / (1-p/(1-p))) +
        Real.sqrt n * Real.exp t * ε :=
  target_weighted_columns W hW g n (fun x => t+l < x ∧ x ≤ z) _ hp hq hm hg hgA
    (fun _ hx => hx.1.le) (fun b => target_band W hW p b (t+l) z)

theorem target_weighted_slice (z : ℝ) (j : ℕ)
    (hp : 0 < p) (hq : p < 1/2) (hm : 0 < m)
    (hg : ∀ b, 0 ≤ g b) (hgA : ∑ b, g b ≤ A) :
    Real.sqrt n * Real.exp t *
      ((∑ b, g b * (waveSlice W (targetEnergy p m) t z (j+1) *
        (targetProj W b * (W * spinRecord p m * Wᴴ) * (targetProj W b)ᴴ)).trace.re) + ε) ≤
      Real.sqrt n / Real.sqrt m * (A * Real.exp (-(j : ℝ)) / (1-p/(1-p))) +
        Real.sqrt n * Real.exp t * ε := by
  refine target_weighted_columns W hW g n
    (fun x => min z (t+j) < x ∧ x ≤ min z (t+j+1)) _ hp hq hm hg hgA ?_
    (fun b => target_band W hW p b (min z (t+j)) (min z (t+j+1)))
  intro x hx
  rcases lt_min_iff.mp (lt_of_lt_of_le hx.1 hx.2) with ⟨hz, _⟩
  rcases lt_or_ge (t+j) z with h|h
  · exact (min_eq_right h.le ▸ hx.1 : t+j < x).le
  · rw [min_eq_left h] at hz
    exact (lt_irrefl _ hz).elim

end QuantumCommon
