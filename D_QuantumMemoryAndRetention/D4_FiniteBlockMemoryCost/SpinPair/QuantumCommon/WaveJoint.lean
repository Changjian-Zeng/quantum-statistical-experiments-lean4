import QuantumCommon.WaveSingle
import QuantumCommon.WaveRange
import QuantumCommon.WaveSum

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

theorem wave_joint (K : I → Matrix F G ℂ) (hk : ∀ i, (K i).rank ≤ k)
    (P Q : T → I → Matrix F F ℂ)
    (hp : ∀ t i, (P t i).IsHermitian) (hi : ∀ t i, P t i * P t i = P t i)
    (hs : ∀ i, (∑ t, P t i) ≤ 1)
    (hq : ∀ t i, (Q t i).IsHermitian) (hj : ∀ t i, Q t i * Q t i = Q t i)
    (x : T → I → G → ℂ) (y : I → G → ℂ) {N c : ℝ} (L : T → ℝ)
    (hN : 0 < N) (hc : 0 < c) (hL : ∀ t, 0 < L t)
    (hx : ∀ t, ∑ i, waveNorm (K i *ᵥ x t i)^2 ≤ N)
    (hy : ∑ i, waveNorm (K i *ᵥ y i)^2 ≤ N)
    (ha : ∀ t i, waveReal (P t i *ᵥ (K i *ᵥ x t i)) (Q t i *ᵥ (K i *ᵥ y i)) ≤
      L t * (waveNorm (P t i *ᵥ (K i *ᵥ x t i)) * waveNorm (Q t i *ᵥ (K i *ᵥ y i))))
    (hr : ∀ t, L t * (c*N) ≤ ∑ i,
      waveReal (P t i *ᵥ (K i *ᵥ x t i)) (Q t i *ᵥ (K i *ᵥ y i))) :
    (Fintype.card T : ℝ) * c^2 ≤ (k : ℝ) := by
  choose w hw hb hwk using fun i => wave_range (K i) (hk i) (fun t => P t i)
    (fun t => hp t i) (fun t => hi t i) (hs i)
  refine band_sum (fun t i => waveNorm (K i *ᵥ x t i)) (fun i => waveNorm (K i *ᵥ y i))
    w hN hc hw hx hy hb fun t => ?_
  exact wave_threshold (hL t) (fun i => K i *ᵥ x t i) (fun i => K i *ᵥ y i)
    (P t) (Q t) (fun i => w i t) (fun i => hw i t) (hq t) (hj t)
    (fun i => hwk i t (x t i)) (ha t) (hr t)

end QuantumCommon
