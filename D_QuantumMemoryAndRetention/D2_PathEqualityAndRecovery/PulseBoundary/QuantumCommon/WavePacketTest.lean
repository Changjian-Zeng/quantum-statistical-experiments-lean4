import QuantumCommon.WavePacketInput
import QuantumCommon.WaveExperiment

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

variable [Fintype F] [DecidableEq F]
variable {G T J B : Type} [Fintype G] [DecidableEq G] [Fintype T] [Fintype J] [Fintype B]

variable [Nonempty I] [DecidableEq I]

set_option maxHeartbeats 900000 in
theorem wave_packet_test [Nonempty B]
    (K : B × J → Matrix F G ℂ)
    (ht : ∀ b, ∑ j, (K (b,j))ᴴ * K (b,j) = 1) (hk : ∀ i, (K i).rank ≤ k)
    (P Q : T → B × J → Matrix F F ℂ)
    (hp : ∀ t i, (P t i).IsHermitian) (hi : ∀ t i, P t i * P t i = P t i)
    (hs : ∀ i, (∑ t, P t i) ≤ 1)
    (hq : ∀ t i, (Q t i).IsHermitian) (hj : ∀ t i, Q t i * Q t i = Q t i)
    (U : T → B → Matrix G I ℂ) (V : B → Matrix G I ℂ) {c : ℝ} (L : T → ℝ)
    (hc : 0 < c) (hL : ∀ t, 0 < L t)
    (hx : ∀ t b, (U t b)ᴴ * U t b = 1) (hy : ∀ b, (V b)ᴴ * V b = 1)
    (ha : ∀ t i, waveReal (P t i *ᵥ (K i *ᵥ wavePacket (U t i.1))) (Q t i *ᵥ (K i *ᵥ wavePacket (V i.1))) ≤
      L t * (waveNorm (P t i *ᵥ (K i *ᵥ wavePacket (U t i.1))) * waveNorm (Q t i *ᵥ (K i *ᵥ wavePacket (V i.1)))))
    (hstart : ∀ t b i j, 2 * L t * c ≤ (Fintype.card I:ℝ) * (((U t b)ᴴ * V b) i j).re)
    (hloss : ∀ t, ∑ i, (waveReal (K i *ᵥ wavePacket (U t i.1)) (K i *ᵥ wavePacket (V i.1)) -
      waveReal (P t i *ᵥ (K i *ᵥ wavePacket (U t i.1))) (Q t i *ᵥ (K i *ᵥ wavePacket (V i.1)))) ≤
      L t * (c * Fintype.card B)) :
    (Fintype.card T : ℝ) * c^2 ≤ (k : ℝ) :=
  wave_blocks K ht hk P Q hp hi hs hq hj
    (fun t b => wavePacket (U t b)) (fun b => wavePacket (V b)) L hc hL
    (fun t b => wave_packet_unit _ (hx t b)) (fun b => wave_packet_unit _ (hy b))
    ha (wave_packet_input U V L hstart) hloss

omit [DecidableEq G] [Fintype T] in
theorem wave_packet_experiment
    (K : B × J → Matrix F G ℂ) (t : T → ℝ) {r c : ℝ}
    (W Z : B × J → Matrix F F ℂ) (X Y : B × J → F → ℝ) (a : ℝ) (R : ℕ)
    (p : ℝ) (U : T → B → Matrix G I ℂ) (V : B → Matrix G I ℂ) (L : T → ℝ)
    (hW : ∀ i, (W i)ᴴ * W i = 1) (hZ : ∀ i, (Z i)ᴴ * Z i = 1) (ha : 0 ≤ a)
    (hr : a+R ≤ r) (hL : ∀ q, 0 < L q) (hx : ∀ t b, (U t b)ᴴ * U t b = 1)
    (hy : ∀ b, (V b)ᴴ * V b = 1)
    (hang : ∀ q i, let u := waveBand (W i) (X i) (t q-a) (t q+R) *ᵥ (K i *ᵥ wavePacket (U q i.1))
                   let v := waveBelow (Z i) (Y i) (p+R) *ᵥ (K i *ᵥ wavePacket (V i.1))
                   waveReal u v ≤ L q * (waveNorm u * waveNorm v))
    (hstart : ∀ q b i j, 2 * L q * c ≤ (Fintype.card I:ℝ) * (((U q b)ᴴ * V b) i j).re)
    (he : ∀ q, waveEvidence W Z X Y (fun i => K i *ᵥ wavePacket (U q i.1))
      (fun i => K i *ᵥ wavePacket (V i.1)) (t q) p a R (L q * (c * Fintype.card B))) :
    waveExperiment K t r c :=
  ⟨W,Z,X,Y,a,R,p,fun q b => wavePacket (U q b),fun b => wavePacket (V b),L,hW,hZ,ha,hr,hL,
    fun q b => wave_packet_unit _ (hx q b),fun b => wave_packet_unit _ (hy b),hang,
    wave_packet_input U V L hstart,he⟩

end QuantumCommon
