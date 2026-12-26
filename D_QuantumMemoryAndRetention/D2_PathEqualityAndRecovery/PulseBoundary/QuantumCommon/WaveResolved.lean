import QuantumCommon.WaveCut
import QuantumCommon.WaveSignal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

def waveResolved (K : B × J → Matrix F G ℂ) (P Q : T → B × J → Matrix F F ℂ)
    (x : T → B → G → ℂ) (y : B → G → ℂ) (c : ℝ) (L : T → ℝ) : Prop :=
    (∀ t, 0 < L t) ∧
    (∀ t b, waveNorm (x t b) = 1) ∧ (∀ b, waveNorm (y b) = 1) ∧
    (∀ t i, waveReal (P t i *ᵥ (K i *ᵥ x t i.1)) (Q t i *ᵥ (K i *ᵥ y i.1)) ≤
      L t * (waveNorm (P t i *ᵥ (K i *ᵥ x t i.1)) * waveNorm (Q t i *ᵥ (K i *ᵥ y i.1)))) ∧
    (∀ t, 2 * L t * (c * Fintype.card B) ≤ ∑ b, waveReal (x t b) (y b)) ∧
    (∀ t, waveCut (fun i => K i *ᵥ x t i.1) (fun i => K i *ᵥ y i.1)
      (fun i => P t i *ᵥ (K i *ᵥ x t i.1)) (fun i => Q t i *ᵥ (K i *ᵥ y i.1))
      (L t * (c * Fintype.card B)))

def waveDetailed (K : B × J → Matrix F G ℂ) (t : T → ℝ) (r c : ℝ) : Prop :=
  ∃ (W Z : B × J → Matrix F F ℂ) (E D : B × J → F → ℝ) (a b : ℝ)
    (p : T → B × J → ℝ) (x : T → B → G → ℂ) (y : B → G → ℂ) (L : T → ℝ),
    (∀ i, (W i)ᴴ * W i = 1) ∧ (∀ i, (Z i)ᴴ * Z i = 1) ∧ a+b ≤ r ∧
    waveResolved K (fun q i => waveBand (W i) (E i) (t q-a) (t q+b))
      (fun q i => waveBelow (Z i) (D i) (p q i)) x y c L


omit [DecidableEq G] [Fintype T] in
theorem wave_resolved (K : B × J → Matrix F G ℂ) (t : T → ℝ) {r c : ℝ}
    (h : waveDetailed K t r c) : waveWindow K t r c := by
  obtain ⟨W,Z,E,D,a,b,p,x,y,L,hW,hZ,hab,hL,hx,hy,ha,hs,he⟩ := h
  exact ⟨W,Z,E,D,a,b,p,x,y,L,hW,hZ,hab,hL,hx,hy,ha,hs,fun q => wave_cut (he q)⟩

end QuantumCommon
