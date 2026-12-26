import DirectCuts
import DirectPolynomial
import DirectPathLower
import DirectSupport

/-! A strict direct cut forces a common gap for all paths of the polynomial hull. -/
namespace QuantumSpectral

open Filter Set Matrix
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {X Y : Fin 2 → Space m}

theorem direct_polynomial_cut (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (o : Bool) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) o r ↔
      ∃ ε : ℝ, 0 < ε ∧ Occ o (fun n =>
        Decomposes (leftDomain (rootAt d '' range X)) (rightDomain (rootAt r '' range Y))
          n (Real.exp (-(n : ℝ) * ε))) := by
  cases o
  · exact (direct_cut_eventually X Y hx hy d r).trans (polynomial_cut_eventually X Y hx hy d r)
  · exact (direct_cut X Y hx hy d r).trans (polynomial_cut X Y hx hy d r)

theorem finite_path_gap (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (o : Bool) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) o r →
      pathRadius (range X) (range Y) d r < 1 := by
  intro hit
  obtain ⟨ε, he, occ⟩ := (direct_polynomial_cut hx hy o d r).mp hit
  let a := Real.exp (-ε / 2)
  have pos : 0 < a := Real.exp_pos _
  have small : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have fs := (finite_range X).image (rootAt d)
  have fr := (finite_range Y).image (rootAt r)
  have shift := finite_local_shift fs fr pos small
  apply lt_of_le_of_lt _ small
  refine csSup_le ⟨0, mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with eq | ⟨hp, p⟩
  · exact eq.trans_le pos.le
  obtain ⟨C, _, bound⟩ := finite_path_lower fs.isCompact fr.isCompact pos small shift p hp.le
  by_contra! bad
  have gap : Real.exp (-ε) < a * t := by
    have eq : Real.exp (-ε) = a * a := by
      unfold a
      rw [← Real.exp_add]
      congr 1
      ring
    exact eq.trans_lt (mul_lt_mul_of_pos_left bad pos)
  have gt : 1 < (a * t) / Real.exp (-ε) := (one_lt_div (Real.exp_pos _)).mpr gap
  obtain ⟨n, dec, high⟩ := (occ.frequent.and_eventually
    ((tendsto_pow_atTop_atTop_of_one_lt gt).eventually (eventually_gt_atTop C))).exists
  rw [div_pow] at high
  have strict := (lt_div_iff₀ (pow_pos (Real.exp_pos _) n)).mp high
  rw [← Real.exp_nat_mul, mul_neg, ← neg_mul] at strict
  exact strict.not_ge (bound n _ (Real.exp_pos _).le dec)

end QuantumSpectral

#print axioms QuantumSpectral.direct_cut
#print axioms QuantumSpectral.direct_cut_eventually
#print axioms QuantumSpectral.finite_path_lower
#print axioms QuantumSpectral.direct_polynomial_cut
#print axioms QuantumSpectral.finite_path_gap

