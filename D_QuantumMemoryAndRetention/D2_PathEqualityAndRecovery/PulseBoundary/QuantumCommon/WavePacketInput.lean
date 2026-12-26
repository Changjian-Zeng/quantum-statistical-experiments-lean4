import QuantumCommon.WavePacketPair
import QuantumCommon.WaveBlocks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [Fintype T] [Fintype J] [Fintype B]

variable [Nonempty I]

omit [Fintype T] in
theorem wave_packet_input (U : T → B → Matrix G I ℂ) (V : B → Matrix G I ℂ)
    (L : T → ℝ) {c : ℝ}
    (h : ∀ t b i j, 2 * L t * c ≤ (Fintype.card I:ℝ) * (((U t b)ᴴ * V b) i j).re) :
    ∀ t, 2 * L t * (c * Fintype.card B) ≤
      ∑ b, waveReal (wavePacket (U t b)) (wavePacket (V b)) := by
  intro t
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  calc
    _ = ∑ _b : B, 2 * L t * c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun b _ => by
      have hz (i j : I) : 2*L t*c/(Fintype.card I:ℝ) ≤ (((U t b)ᴴ * V b) i j).re := by
        rw [div_le_iff₀ hn, mul_comm _ (Fintype.card I:ℝ)]
        exact h t b i j
      have hp := wave_packet_pair (U t b) (V b) hz
      rw [mul_div_cancel₀ _ hn.ne'] at hp
      exact hp

end QuantumCommon
