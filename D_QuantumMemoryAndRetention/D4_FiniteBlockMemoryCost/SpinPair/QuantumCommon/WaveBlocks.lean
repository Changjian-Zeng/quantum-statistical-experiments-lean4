import QuantumCommon.WaveJoint
import QuantumCommon.WaveBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

set_option maxHeartbeats 800000 in
theorem wave_blocks [Nonempty B]
    (K : B × J → Matrix F G ℂ)
    (ht : ∀ b, ∑ j, (K (b,j))ᴴ * K (b,j) = 1) (hk : ∀ i, (K i).rank ≤ k)
    (P Q : T → B × J → Matrix F F ℂ)
    (hp : ∀ t i, (P t i).IsHermitian) (hi : ∀ t i, P t i * P t i = P t i)
    (hs : ∀ i, (∑ t, P t i) ≤ 1)
    (hq : ∀ t i, (Q t i).IsHermitian) (hj : ∀ t i, Q t i * Q t i = Q t i)
    (x : T → B → G → ℂ) (y : B → G → ℂ) {c : ℝ} (L : T → ℝ)
    (hc : 0 < c) (hL : ∀ t, 0 < L t)
    (hx : ∀ t b, waveNorm (x t b) = 1) (hy : ∀ b, waveNorm (y b) = 1)
    (ha : ∀ t i, waveReal (P t i *ᵥ (K i *ᵥ x t i.1)) (Q t i *ᵥ (K i *ᵥ y i.1)) ≤
      L t * (waveNorm (P t i *ᵥ (K i *ᵥ x t i.1)) * waveNorm (Q t i *ᵥ (K i *ᵥ y i.1))))
    (hstart : ∀ t, 2 * L t * (c * Fintype.card B) ≤ ∑ b, waveReal (x t b) (y b))
    (hloss : ∀ t, ∑ i, (waveReal (K i *ᵥ x t i.1) (K i *ᵥ y i.1) -
      waveReal (P t i *ᵥ (K i *ᵥ x t i.1)) (Q t i *ᵥ (K i *ᵥ y i.1))) ≤
      L t * (c * Fintype.card B)) :
    (Fintype.card T : ℝ) * c^2 ≤ (k : ℝ) := by
  have hnorm (z : B → G → ℂ) (hz : ∀ b, waveNorm (z b) = 1) :
      ∑ i, waveNorm (K i *ᵥ z i.1)^2 ≤ (Fintype.card B : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ b : B, waveNorm (z b)^2 := Finset.sum_congr rfl fun b _ =>
        wave_kraus (fun j => K (b,j)) (ht b) _
      _ ≤ _ := by simp [hz]
  refine wave_joint K hk P Q hp hi hs hq hj (fun t i => x t i.1) (fun i => y i.1)
    (N := Fintype.card B) L (by positivity) hc hL (fun t => hnorm _ (hx t)) (hnorm _ hy) ha ?_
  intro t
  have hh : ∑ i, waveReal (K i *ᵥ x t i.1) (K i *ᵥ y i.1) = ∑ b, waveReal (x t b) (y b) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => wave_inner (fun j => K (b,j)) (ht b) (x t b) (y b)
  have he := hloss t
  rw [Finset.sum_sub_distrib, hh] at he
  linarith only [he, hstart t]

end QuantumCommon
