import QuantumCommon.WaveEvidence
import QuantumCommon.WaveTotal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

def waveExperiment (K : B × J → Matrix F G ℂ) (t : T → ℝ) (r c : ℝ) : Prop :=
  ∃ (W Z : B × J → Matrix F F ℂ) (X Y : B × J → F → ℝ) (a : ℝ) (R : ℕ)
    (p : ℝ) (x : T → B → G → ℂ) (y : B → G → ℂ) (L : T → ℝ),
    (∀ i, (W i)ᴴ * W i = 1) ∧ (∀ i, (Z i)ᴴ * Z i = 1) ∧ 0 ≤ a ∧ a+R ≤ r ∧
    (∀ q, 0 < L q) ∧ (∀ q b, waveNorm (x q b) = 1) ∧ (∀ b, waveNorm (y b) = 1) ∧
    (∀ q i, let u := waveBand (W i) (X i) (t q-a) (t q+R) *ᵥ (K i *ᵥ x q i.1)
            let v := waveBelow (Z i) (Y i) (p+R) *ᵥ (K i *ᵥ y i.1)
            waveReal u v ≤ L q * (waveNorm u * waveNorm v)) ∧
    (∀ q, 2 * L q * (c * Fintype.card B) ≤ ∑ b, waveReal (x q b) (y b)) ∧
    (∀ q, waveEvidence W Z X Y (fun i => K i *ᵥ x q i.1) (fun i => K i *ᵥ y i.1)
      (t q) p a R (L q * (c * Fintype.card B)))

omit [DecidableEq G] [Fintype T] in
theorem wave_experiment (K : B × J → Matrix F G ℂ) (t : T → ℝ) {r c : ℝ}
    (h : waveExperiment K t r c) : waveDetailed K t r c := by
  obtain ⟨W,Z,X,Y,a,R,p,x,y,L,hW,hZ,ha,hr,hL,hx,hy,hb,hs,he⟩ := h
  exact ⟨W,Z,X,Y,a,R,fun _ _ => p+R,x,y,L,hW,hZ,hr,hL,hx,hy,hb,hs,
    fun q => wave_evidence W Z X Y _ _ _ _ _ _ _ hW ha (he q)⟩

end QuantumCommon
