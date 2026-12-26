import QuantumCommon.WaveBlocks
import QuantumCommon.WaveBands

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

def waveSignal (K : B × J → Matrix F G ℂ) (P Q : T → B × J → Matrix F F ℂ)
    (x : T → B → G → ℂ) (y : B → G → ℂ) (c : ℝ) (L : T → ℝ) : Prop :=
    (∀ t, 0 < L t) ∧
    (∀ t b, waveNorm (x t b) = 1) ∧ (∀ b, waveNorm (y b) = 1) ∧
    (∀ t i, waveReal (P t i *ᵥ (K i *ᵥ x t i.1)) (Q t i *ᵥ (K i *ᵥ y i.1)) ≤
      L t * (waveNorm (P t i *ᵥ (K i *ᵥ x t i.1)) * waveNorm (Q t i *ᵥ (K i *ᵥ y i.1)))) ∧
    (∀ t, 2 * L t * (c * Fintype.card B) ≤ ∑ b, waveReal (x t b) (y b)) ∧
    (∀ t, ∑ i, (waveReal (K i *ᵥ x t i.1) (K i *ᵥ y i.1) -
      waveReal (P t i *ᵥ (K i *ᵥ x t i.1)) (Q t i *ᵥ (K i *ᵥ y i.1))) ≤
      L t * (c * Fintype.card B))

def waveWindow (K : B × J → Matrix F G ℂ) (t : T → ℝ) (r c : ℝ) : Prop :=
  ∃ (W Z : B × J → Matrix F F ℂ) (E D : B × J → F → ℝ) (a b : ℝ)
    (p : T → B × J → ℝ) (x : T → B → G → ℂ) (y : B → G → ℂ) (L : T → ℝ),
    (∀ i, (W i)ᴴ * W i = 1) ∧ (∀ i, (Z i)ᴴ * Z i = 1) ∧ a+b ≤ r ∧
    waveSignal K (fun q i => waveBand (W i) (E i) (t q-a) (t q+b))
      (fun q i => waveBelow (Z i) (D i) (p q i)) x y c L

set_option maxHeartbeats 800000 in
theorem wave_window [Nonempty B] (K : B × J → Matrix F G ℂ)
    (ht : ∀ b, ∑ j, (K (b,j))ᴴ * K (b,j) = 1) (hk : ∀ i, (K i).rank ≤ k)
    (t : T → ℝ) {r c : ℝ} (hc : 0 < c) (hs : ∀ i j, i ≠ j → r ≤ |t i-t j|)
    (h : waveWindow K t r c) : (Fintype.card T : ℝ) * c^2 ≤ (k : ℝ) := by
  obtain ⟨W,Z,E,D,a,b,p,x,y,L,hW,hZ,hab,hL,hx,hy,ha,hs₀,he⟩ := h
  have hp (q : T) (i : B × J) := wave_band (W i) (E i) (hW i) (t q-a) (t q+b)
  have hq (q : T) (i : B × J) := wave_below (Z i) (D i) (hZ i) (p q i)
  exact wave_blocks K ht hk (fun q i => waveBand (W i) (E i) (t q-a) (t q+b))
    (fun q i => waveBelow (Z i) (D i) (p q i))
    (fun q i => (hp q i).1) (fun q i => (hp q i).2)
    (fun i => wave_bands (W i) (E i) (hW i) t a b (fun q l ne => hab.trans (hs q l ne)))
    (fun q i => (hq q i).1) (fun q i => (hq q i).2) x y L hc hL hx hy ha hs₀ he

end QuantumCommon
