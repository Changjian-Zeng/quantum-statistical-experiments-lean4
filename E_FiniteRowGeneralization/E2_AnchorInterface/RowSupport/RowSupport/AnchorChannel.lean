import RowSupport.AnchoredRows
import QuantumCommon.Operational
import QuantumCommon.Laws
import QuantumErasure.Stochastic

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def anchorSource : Fin 3 → Fin 3 → ℝ :=
  ![![1/2,1/2,0], ![9/20,1/20,1/2], ![1/20,9/20,1/2]]

def anchorTarget : Fin 3 → Fin 3 → ℝ :=
  ![![1,0,0], ![4/5,3/25,2/25], ![4/5,2/25,3/25]]

/-- A stochastic kernel on words acts on every diagonal row through one channel. -/
theorem row_word_channel {I J τ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n m : ℕ} (x : τ → I → ℝ) (y : τ → J → ℝ)
    (T : (Fin n → I) → (Fin m → J) → ℝ)
    (hp : ∀ u v, 0 ≤ T u v) (hs : ∀ u, ∑ v, T u v = 1)
    (he : ∀ i (v : Fin m → J), ∑ u, (∏ j, x i (u j)) * T u v = ∏ j, y i (v j)) :
    plainBlocks (fun i => diagonal (fun a => (x i a : ℂ)))
      (fun i => diagonal (fun b => (y i b : ℂ))) n m := by
  obtain ⟨Φ,hΦ⟩ := QuantumErasure.stochastic_channel (fun v u => T u v) (fun v u => hp u v) hs
  refine ⟨Φ,fun i => ?_⟩
  dsimp only
  rw [law_diag (x i) n, law_diag (y i) m, hΦ]
  apply congrArg Matrix.diagonal
  funext v
  apply congrArg Complex.ofReal
  unfold law
  rw [← he i v]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

theorem anchor_channel {n m : ℕ} (T : (Fin n → Fin 3) → (Fin m → Fin 3) → ℝ)
    (hp : ∀ u v, 0 ≤ T u v) (hs : ∀ u, ∑ v, T u v = 1)
    (he : ∀ i (v : Fin m → Fin 3),
      ∑ u, (∏ j, anchorSource i (u j)) * T u v = ∏ j, anchorTarget i (v j)) :
    plainBlocks anchorInput anchorGoal n m :=
  row_word_channel anchorSource anchorTarget T hp hs he

end QuantumCommon
