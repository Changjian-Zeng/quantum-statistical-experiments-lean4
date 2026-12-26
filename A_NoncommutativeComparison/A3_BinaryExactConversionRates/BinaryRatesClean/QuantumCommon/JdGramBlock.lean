import QuantumCommon.JdGram
import QuantumCommon.JdRepair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {I O F τ : Type} [Fintype I] [Fintype F] [Fintype τ] [Fintype O]

/-- One input factorization, one family of entire success columns and one PSD
completion. The block weights need not have full rank. -/
def JdGramInput (Z : τ → Sq I) (S : τ → Sq O) (z : τ → F → ℂ) : Prop :=
  ∃ (δ : τ → Type) (_ : ∀ i, Fintype (δ i)) (E : Type) (_ : Fintype E)
    (A : Matrix I (Σ i, δ i) ℂ) (X : (i : τ) → Matrix (δ i) (δ i) ℂ)
    (L : E → Matrix O (Σ i, δ i) ℂ) (B : Sq (Σ i, δ i)),
    (∀ i, (X i).PosSemidef) ∧
    (∀ i, columns A i * X i * (columns A i)ᴴ = Z i) ∧
    (∀ i, (∑ e, columns (L e) i * X i * (columns (L e) i)ᴴ) = S i) ∧
    B.PosSemidef ∧
    ∀ x y, (star (z x.1) ⬝ᵥ z y.1) * B x y = (Aᴴ * A - ∑ e, (L e)ᴴ * L e) x y

variable [DecidableEq I] [DecidableEq O] [DecidableEq F] [Nonempty F]

theorem jdGram_block {Z : τ → Sq I} {S : τ → Sq O} {z : τ → F → ℂ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (h : JdGramInput Z S z) :
    Exact Z (fun i => fromBlocks (S i) 0 0 (((1 - (S i).trace.re : ℝ) : ℂ) • vecProj (z i))) := by
  obtain ⟨δ,d,E,e,A,X,L,B,hX,ha,hs,hB,hg⟩ := h
  simpa only [ha, hs] using jdGram_exact A X L z B hX
    (fun i => by rw [ha]; exact (hZ i).2) hz hB hg

theorem jdGram_repair {X : Fin 2 → Sq I} {Y S : Fin 2 → Sq O} {z : Fin 2 → F → ℂ}
    {p : Fin 2 → ℝ} {L : ℝ} {n j : ℕ}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1) (hL : 0 ≤ L)
    (hS : ∀ i, LoewnerLE (S i) ((L : ℂ) • Y i))
    (hg : JdGramInput (fcBlock X n) S z)
    (h : Exact X (ternary (p 0) (p 1)))
    (hj : ∀ i, 0 ≤ p i ^ j ∧ p i ^ j ≤ 1 / (1+L)) :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      Exact (fcBlock X (n+j)) (fun i => fromBlocks ((q i : ℂ) • Y i) 0 0
        (((1-q i : ℝ) : ℂ) • vecProj (z i))) :=
  jdRepair_rows (p := p) hx hy (fun i => jdGram_ray_state (hz i)) hL hS
    (jdGram_block (fcBlock_state hx n) hz hg) h hj

end QuantumCommon
