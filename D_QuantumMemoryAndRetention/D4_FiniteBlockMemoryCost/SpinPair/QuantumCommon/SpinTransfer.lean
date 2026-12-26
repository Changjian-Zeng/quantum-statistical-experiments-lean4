import QuantumCommon.SpinExact
import QuantumCommon.SpinChannelRank
import QuantumCommon.SpinErrorHalf

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {G H Y Z : Type} [Fintype G] [Fintype H] [Fintype Y] [Fintype Z]
  [DecidableEq G] [DecidableEq H] [DecidableEq Y] [DecidableEq Z]

def spinNear (X Y : Matrix G G ℂ) (ε : ℝ) : Prop :=
  X.trace.re = Y.trace.re ∧ ∃ hd : (X-Y).IsHermitian, (∑ i, |hd.eigenvalues i|)/2 ≤ ε

theorem spin_near_map (Φ : CPTPMap G H) {X Y : Matrix G G ℂ} {ε : ℝ}
    (he : spinNear X Y ε) : spinNear (Φ.apply X) (Φ.apply Y) ε := by
  obtain ⟨ht,hd,hh⟩ := he
  exact ⟨by rwa [Φ.apply_trace, Φ.apply_trace],spin_error_contract Φ X Y hd ht hh⟩

theorem spin_bridge (Φ : CPTPMap H Z) (K : CPTPMap G H) (Ψ : CPTPMap Y G)
    {X : Matrix G G ℂ} {W : Matrix H H ℂ}
    {P : Matrix Y Y ℂ} {Q : Matrix Z Z ℂ} {ε : ℝ}
    (hp : Ψ.apply P = X) (hq : Φ.apply W = Q)
    (he : spinNear (K.apply X) W ε) :
    spinNear (((Φ.comp K).comp Ψ).apply P) Q ε := by
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,hp,← hq]
  exact spin_near_map Φ he

variable {I : Type}

def spinTask (k : ℕ) (X : I → Matrix G G ℂ) (W : I → Matrix H H ℂ) (ε : I → ℝ) : Prop :=
  ∃ K : CPTPMap G H, (∀ i, (K.kraus i).rank ≤ k) ∧ ∀ i, spinNear (K.apply (X i)) (W i) (ε i)

theorem spin_task_map {k : ℕ} (Φ : CPTPMap H Z) (Ψ : CPTPMap Y G)
    (X : I → Matrix G G ℂ) (W : I → Matrix H H ℂ)
    (P : I → Matrix Y Y ℂ) (Q : I → Matrix Z Z ℂ) {ε : I → ℝ}
    (hp : ∀ i, Ψ.apply (P i) = X i) (hq : ∀ i, Φ.apply (W i) = Q i)
    (he : spinTask k X W ε) : spinTask k P Q ε := by
  obtain ⟨K,hk,hh⟩ := he
  exact ⟨_,spin_channel_rank Φ K Ψ hk,fun i => spin_bridge Φ K Ψ (hp i) (hq i) (hh i)⟩

end QuantumCommon
