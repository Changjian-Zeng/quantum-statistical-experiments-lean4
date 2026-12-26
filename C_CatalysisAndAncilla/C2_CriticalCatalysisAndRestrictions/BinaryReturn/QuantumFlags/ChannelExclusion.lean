import QuantumFlags.ClassicalReturn
import QuantumFlags.KrausPullback
import QuantumFlags.LabelBlocks
import QuantumFlags.LabelOutput

namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
variable {J D R : Type*} [Fintype J] [DecidableEq J] [Fintype D] [Fintype R]

/-- The two rows use the same channel. A positive classical distribution
is restored independently, and the second output row stays exact.
The first output admits a positive difference decomposition. -/
theorem no_padded_channel (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) (U A B : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ)
    (hu : U.PosSemidef) (ht : U.trace = 1)
    (diff : U - zeroPad D (target P) = A - B)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ta : A.trace.re ≤ 10*eta) (tb : B.trace.re ≤ 10*eta)
    (K : R → Matrix (J × (Fin 5 ⊕ D)) (SourceSpace × J) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1) :
    ¬ ((∑ r, K r * (sourceLeft ⊗ₖ labelState a) * (K r)ᴴ) = labelState a ⊗ₖ U ∧
       (∑ r, K r * (sourceRight ⊗ₖ labelState b) * (K r)ᴴ) =
        labelState b ⊗ₖ zeroPad D (target Q)) := by
  classical
  rintro ⟨l,r⟩
  obtain ⟨E,hp,hs,meas⟩ := kraus_pullback K tp labelObs
  obtain ⟨G,hg,sg,diag⟩ := label_blocks E hp hs
  apply no_expanded_return a b ha hb ma U A B hu ht diff hA hB ta tb
  refine ⟨G,hg,sg,?_,?_⟩
  · intro z
    rw [← diag sourceLeft a z, meas, l]
    exact label_output _ _ _
  · intro z
    rw [← diag sourceRight b z, meas, r]
    exact label_output _ _ _

private theorem exact_output (a : J → ℝ) (u : Fin 4 → ℝ) (z : J × Fin 5) :
    groupedDiagonal id (labelState a ⊗ₖ target u) z = a z.1 * flagged u z.2 := by
  simp [groupedDiagonal, labelState, target_diagonal]

/-- Exact exclusion on the actual five-dimensional target, without padding. -/
theorem no_exact_channel (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) (K : R → Matrix (J × Fin 5) (SourceSpace × J) ℂ)
    (tp : ∑ r, (K r)ᴴ * K r = 1) :
    ¬ ((∑ r, K r * (sourceLeft ⊗ₖ labelState a) * (K r)ᴴ) = labelState a ⊗ₖ target P ∧
       (∑ r, K r * (sourceRight ⊗ₖ labelState b) * (K r)ᴴ) = labelState b ⊗ₖ target Q) := by
  rintro ⟨l,r⟩
  obtain ⟨E,hp,hs,meas⟩ := kraus_pullback K tp id
  obtain ⟨G,hg,sg,diag⟩ := label_blocks E hp hs
  apply no_classical_return a b ha hb ma (flagged P)
    (fun i => (flagged_pos P P_pos i).le) (flagged_mass P P_sum) (by norm_num [eta])
  refine ⟨G,hg,sg,?_,?_⟩
  · intro z
    rw [← diag sourceLeft a z, meas, l]
    exact exact_output _ _ _
  · intro z
    rw [← diag sourceRight b z, meas, r]
    exact exact_output _ _ _

end QuantumFlags
