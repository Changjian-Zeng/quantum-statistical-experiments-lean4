import QuantumCommon.PulseRecoverSquare
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


theorem pulse_recover_test (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (ht : ∀ X, ∀ V ∈ G, trace (T X * V.2 * σ) = trace (X * V.1))
    (P : Matrix (ι × κ) (ι × κ) ℂ) (hp : P ∈ pulseLift G) :
    0 ≤ trace (choiOnPairs T * (Pᴴ * P) * ((1 : Matrix ι ι ℂ) ⊗ₖ σ)) := by
  change ∀ i j, ∃ U ∈ G, U.2 = pulseBlock P i j at hp
  choose A ha ha' using hp
  have hm (i j k : ι) :
      trace (pulseBlock (choiOnPairs T) i j *
          (pulseBlock Pᴴ j k * pulseBlock P k i) * σ) =
      trace (single i j (1 : ℂ) * ((A k j).1ᴴ * (A k i).1)) := by
    rw [pulse_block_star,← ha',← ha']
    exact ht (single i j 1) (star (A k j) * A k i)
      (G.mul_mem (G.star_mem' (ha k j)) (ha k i))
  rw [pulse_block_trace]
  simp only [pulse_block_right]
  simp only [pulse_block_mul,Matrix.sum_mul,Matrix.mul_sum,trace_sum,hm]
  exact pulse_recover_square (fun k j => (A k j).1)

end QuantumCommon
