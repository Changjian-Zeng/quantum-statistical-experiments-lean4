import QuantumCommon.SteadyShort
import QuantumCommon.SteadyState
import QuantumCommon.SteadySupport
import QuantumCommon.SteadyReturn

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {F E : Type} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]
    {b : ℕ} [NeZero b] {ρ : Matrix F F ℂ}

/-- A single stationary restriction works for the entire comparison cone. -/
theorem steady_lift (Φ : CPTPMap (F × Fin b) (E × Fin b))
    (hρ : IsQuantumState ρ) (hp : ρ.PosDef) :
    ∃ r : ℕ, 0 < r ∧ r ≤ b ∧ ∃ J : Matrix (Fin b) (Fin r) ℂ, Jᴴ * J = 1 ∧
    ∃ ω : Matrix (Fin r) (Fin r) ℂ, IsQuantumState ω ∧ ω.PosDef ∧
    ∃ Ψ : CPTPMap (F × Fin r) (E × Fin r),
      (∀ j, ∃ i, (Ψ.kraus j).rank ≤ (Φ.kraus i).rank) ∧
      auxMarginal (Ψ.apply (ρ ⊗ₖ ω)) = ω ∧
      ∀ (P : Matrix F F ℂ) (Q : Matrix E E ℂ) (D : Matrix (Fin b) (Fin b) ℂ), P.PosDef → Q.PosDef → D.PosDef → Φ.apply (P ⊗ₖ D) ≤ Q ⊗ₖ D →
        (cutAux J D).PosDef ∧ Ψ.apply (P ⊗ₖ cutAux J D) ≤ Q ⊗ₖ cutAux J D := by
  obtain ⟨τ, ht, hf⟩ := steady_state Φ hρ
  obtain ⟨r,hr,J,hJ,hp',hW,hs⟩ := steady_support Φ hp ht hf
  have hle := (Matrix.rank_mul_le_right Jᴴ J).trans (Matrix.rank_le_card_height J)
  rw [hJ,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at hle
  let U := (1 : Matrix F F ℂ) ⊗ₖ J
  let V := (1 : Matrix E E ℂ) ⊗ₖ J
  have he : ∀ j, V * (Vᴴ * Φ.kraus j * U) = Φ.kraus j * U := by
    intro j
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact hs j
  have hU := steady_tensor_iso F hJ
  have hV := steady_tensor_iso E hJ
  obtain ⟨hw,hfix⟩ := steady_return Φ ht hf hW hU hV he
  refine ⟨r,hr,hle,J,hJ,_,hw,hp',carry_channel Φ U V hU hV he,?_,hfix,?_⟩
  · exact fun j => ⟨j,carry_channel_rank Φ U V hU hV he j⟩
  · exact fun _ _ _ p q d h => ⟨steady_cut_pd hJ d,steady_cut_channel Φ hJ he p q d h⟩

/-- No regularity, cardinality or simultaneous diagonalization of the index
family is assumed. The auxiliary is shorted in one fixed frame. -/
theorem steady_family {I : Type*} (Φ : CPTPMap (F × Fin b) (E × Fin b))
    (hρ : IsQuantumState ρ) (hp : ρ.PosDef) (hk : ∀ j, (Φ.kraus j).rank ≤ k)
    (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ)
    (D : I → Matrix (Fin b) (Fin b) ℂ)
    (hP : ∀ i, (P i).PosDef) (hQ : ∀ i, (Q i).PosDef) (hD : ∀ i, (D i).PosDef)
    (hm : ∀ i, Φ.apply (P i ⊗ₖ D i) ≤ Q i ⊗ₖ D i) :
    ∃ r : ℕ, 0 < r ∧ r ≤ b ∧ ∃ J : Matrix (Fin b) (Fin r) ℂ, Jᴴ * J = 1 ∧
    ∃ ω : Matrix (Fin r) (Fin r) ℂ, IsQuantumState ω ∧ ω.PosDef ∧
    ∃ Ψ : CPTPMap (F × Fin r) (E × Fin r), (∀ j, (Ψ.kraus j).rank ≤ k) ∧
      auxMarginal (Ψ.apply (ρ ⊗ₖ ω)) = ω ∧
      ∀ i, (cutAux J (D i)).PosDef ∧
        Ψ.apply (P i ⊗ₖ cutAux J (D i)) ≤ Q i ⊗ₖ cutAux J (D i) := by
  obtain ⟨r,hr,hle,J,hJ,ω,hw,hw',Ψ,hj,hf,he⟩ := steady_lift Φ hρ hp
  refine ⟨r,hr,hle,J,hJ,ω,hw,hw',Ψ,?_,hf,fun i => he _ _ _ (hP i) (hQ i) (hD i) (hm i)⟩
  intro j
  obtain ⟨i,hi⟩ := hj j
  exact hi.trans (hk i)

end QuantumCommon
