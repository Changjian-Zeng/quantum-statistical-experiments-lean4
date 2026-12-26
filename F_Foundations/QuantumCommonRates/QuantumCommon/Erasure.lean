import QuantumCommon.Measurement
import QuantumErasure.Coordinates
import QuantumErasure.Slack

/-! Recover the three-label erasure criterion by the arbitrary finite POVM lift. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QuantumErasure
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The off-diagonal Gram block lies entirely in the failure outcome. Conversely
the three positive pieces give one measurement, by the general lifting theorem. -/
theorem erasure_iff (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (p q : ℝ)
    (ha : (A * Aᴴ).trace = 1) (hb : (B * Bᴴ).trace = 1) (hp : p ≤ 1) (hq : q ≤ 1) :
    QuantumErasure.Converts (A * Aᴴ) (B * Bᴴ) p q ↔ QuantumErasure.FailureGram A B p q := by
  unfold QuantumErasure.Converts
  rw [readout_iff]
  constructor
  · rintro ⟨E, he, hs, hx, hy⟩
    exact to_failure_gram A B p q E he hs hx hy
  rintro ⟨L, R, hl, hr, hg, pl, qr⟩
  rw [trace_mul_comm] at ha hb
  obtain ⟨L', R', hl', hr', hg', pl', qr'⟩ :=
    fill_slack _ _ _ _ _ p q ha hb hp hq hl hr hg pl qr
  let D : Fin 3 → Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    ![fromBlocks (Aᴴ * A - L') 0 0 0,
      fromBlocks L' (Aᴴ * B) (Aᴴ * B)ᴴ R',
      fromBlocks 0 0 0 (Bᴴ * B - R')]
  have hD : ∀ i, (D i).PosSemidef := by
    intro i
    fin_cases i
    · exact blockDiagonal_psd hl' (PosSemidef.zero (n := β))
    · exact hg'
    · exact blockDiagonal_psd (PosSemidef.zero (n := α)) hr'
  have hs : (∑ i, D i) = (joinPrep A B)ᴴ * joinPrep A B := by
    rw [Fin.sum_univ_three, prep_blocks]
    simp [D, fromBlocks_add]
  obtain ⟨E, hE, hsum, he⟩ := lift_povm (joinPrep A B) D hD hs
  have a := he 0
  have b := he 1
  have c := he 2
  simp [D, compress_blocks, fromBlocks_inj] at a b c
  refine ⟨E, hE, hsum, ?_, ?_⟩
  · intro i
    rw [outcome_trace]
    fin_cases i <;> simp [a.1, b.1, c.1, trace_sub, ha, pl']
  · intro i
    rw [outcome_trace]
    fin_cases i <;> simp [a.2.2.2, b.2.2.2, c.2.2.2, trace_sub, hb, qr']

end QuantumCommon
