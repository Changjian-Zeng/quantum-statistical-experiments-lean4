import QuantumCommon.SteadyLift
import QuantumCommon.SteadyPath

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {m n t e : ℕ} {A : Fin 2 → Matrix (Fin r) (Fin r) ℂ}
    {B : Fin 2 → Matrix (Fin t) (Fin t) ℂ}

/-- The fixed state and the restricted channel are chosen before the path
parameter. The auxiliary path is shorted after taking the mean. -/
def stationarySegment (k n m : ℕ)
    (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ) (B : Fin 2 → Matrix (Fin t) (Fin t) ℂ)
    (ρ : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ W : Fin 2 → Matrix (Fin b) (Fin b) ℂ, (∀ i, (W i).PosDef) ∧
  ∃ u : ℕ, 0 < u ∧ u ≤ b ∧ ∃ J : Matrix (Fin b) (Fin u) ℂ, Jᴴ * J = 1 ∧
  ∃ ω : Matrix (Fin u) (Fin u) ℂ, IsQuantumState ω ∧ ω.PosDef ∧
  ∃ Ψ : CPTPMap ((Fin n → Fin r) × Fin u) ((Fin m → Fin t) × Fin u),
    (∀ j, (Ψ.kraus j).rank ≤ k) ∧ auxMarginal (Ψ.apply (ρ ⊗ₖ ω)) = ω ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ D, HasMean (W 0) (W 1) s D ∧ (cutAux J D).PosDef ∧
      ∀ P Q, HasMean (A 0) (A 1) s P → HasMean (B 0) (B 1) s Q →
        Ψ.apply (tensorPowerMat P n ⊗ₖ cutAux J D) ≤ tensorPowerMat Q m ⊗ₖ cutAux J D

theorem segment_stationary (ha : ∀ i, (A i).PosDef) (hb : ∀ i, (B i).PosDef)
    (h : segmentComparison k n m A B)
    {ρ : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ} (hρ : IsQuantumState ρ) (hp : ρ.PosDef) :
    stationarySegment k n m A B ρ := by
  obtain ⟨b,hb',W,hw,Φ,hk,hΦ⟩ := h
  let : NeZero b := ⟨hb'.ne'⟩
  obtain ⟨u,hu,hle,J,hJ,ω,hω,hω',Ψ,hj,hf,he⟩ := steady_lift Φ hρ hp
  refine ⟨b,hb',W,hw,u,hu,hle,J,hJ,ω,hω,hω',Ψ,?_,hf,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := hj j
    exact hi.trans (hk i)
  · intro s hs
    obtain ⟨D,hD⟩ := hasMean_exists (hw 0).posSemidef (hw 1).posSemidef s
    have hd := path_definite (hw 0) (hw 1) hD
    refine ⟨D,hD,steady_cut_pd hJ hd,?_⟩
    intro P Q hP hQ
    exact (he _ _ _ (tensorPowerMat_posDef (path_definite (ha 0) (ha 1) hP) n)
      (tensorPowerMat_posDef (path_definite (hb 0) (hb 1) hQ) m) hd
      (hΦ s hs P Q D hP hQ hD)).2

theorem memory_stationary [NeZero r] [NeZero a] [NeZero e]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hA : shortPair X A) (hB : shortPair Y B)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i))
    {ρ : Matrix (Fin n → Fin r) (Fin n → Fin r) ℂ} (hρ : IsQuantumState ρ) (hp : ρ.PosDef) :
    stationarySegment k n m A B ρ :=
  segment_stationary hA.1 hB.1 (memory_segment hx hy hd hn hA hB h) hρ hp

end QuantumCommon
