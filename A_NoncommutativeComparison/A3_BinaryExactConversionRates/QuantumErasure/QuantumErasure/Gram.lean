import QuantumErasure.Coordinates
import QuantumErasure.Lift
import QuantumErasure.Readout
import QuantumErasure.Slack

noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The failure Gram criterion, allowing dependent columns and singular states. -/
theorem gram_iff (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (p q : ℝ)
    (ha : (A * Aᴴ).trace = 1) (hb : (B * Bᴴ).trace = 1) (hp : p ≤ 1) (hq : q ≤ 1) :
    Converts (A * Aᴴ) (B * Bᴴ) p q ↔ FailureGram A B p q := by
  unfold Converts
  rw [readout_iff]
  constructor
  · rintro ⟨E, he, hs, hx, hy⟩
    exact to_failure_gram A B p q E he hs hx hy
  rintro ⟨L, R, hl, hr, hg, pl, qr⟩
  rw [trace_mul_comm] at ha hb
  obtain ⟨L', R', hl', hr', hg', pl', qr'⟩ :=
    fill_slack _ _ _ _ _ p q ha hb hp hq hl hr hg pl qr
  have hd := blockDiagonal_psd hl' (PosSemidef.zero (n := β))
  have hf := blockDiagonal_psd (PosSemidef.zero (n := α)) hr'
  obtain ⟨P, Q, S, hP, hQ, hS, hs, a, b, c⟩ :=
    lift_three (joinPrep A B) _ _ _ hd hg' hf (by
      rw [prep_blocks, fromBlocks_add, fromBlocks_add]
      simp)
  rw [compress_blocks, fromBlocks_inj] at a b c
  refine ⟨![P, Q, S], ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hP
    · exact hQ
    · exact hS
  · rw [Fin.sum_univ_three]
    exact hs
  · intro k
    rw [outcome_trace]
    fin_cases k <;> simp [a.1, b.1, c.1, trace_sub, ha, pl']
  · intro k
    rw [outcome_trace]
    fin_cases k <;> simp [a.2.2.2, b.2.2.2, c.2.2.2, trace_sub, hb, qr']

/-- Canonical formulation on density matrices. No factorization or basis is input. -/
theorem states_iff {X Y : Matrix ι ι ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) :
    Converts X Y p q ↔ FailureGram (CFC.sqrt X) (CFC.sqrt Y) p q := by
  simpa only [prep_factor hx.1, prep_factor hy.1] using
    gram_iff (CFC.sqrt X) (CFC.sqrt Y) p q (by rw [prep_factor hx.1, hx.2])
      (by rw [prep_factor hy.1, hy.2]) hp hq

/-- Changing preparation columns leaves feasibility invariant. -/
theorem failure_gram_independent {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (A : Matrix ι α ℂ) (B : Matrix ι β ℂ) (A' : Matrix ι γ ℂ) (B' : Matrix ι δ ℂ)
    (hA : A * Aᴴ = A' * A'ᴴ) (hB : B * Bᴴ = B' * B'ᴴ)
    (ha : (A * Aᴴ).trace = 1) (hb : (B * Bᴴ).trace = 1)
    (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) :
    FailureGram A B p q ↔ FailureGram A' B' p q := by
  rw [← gram_iff A B p q ha hb hp hq, hA, hB]
  exact gram_iff A' B' p q (hA ▸ ha) (hB ▸ hb) hp hq

end QuantumErasure
