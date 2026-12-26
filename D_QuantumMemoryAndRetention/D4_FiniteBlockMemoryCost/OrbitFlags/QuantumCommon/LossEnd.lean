import QuantumCommon.LossTower
import QuantumCommon.LossMove

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

def dominatedChannel (k : ℕ) {ι ο : Type} [Fintype ι] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο]
    (X : Fin 2 → Matrix ι ι ℂ) (Y : Fin 2 → Matrix ο ο ℂ) : Prop :=
  ∃ Ψ : CPTPMap ι ο, (∀ j, (Ψ.kraus j).rank ≤ k) ∧
    ∀ i, Ψ.apply (X i) ≤ Y i

def sharedFactor (k n m : ℕ) {r s : ℕ}
    (A : Fin 2 → Matrix (Fin r) (Fin r) ℂ)
    (B : Fin 2 → Matrix (Fin s) (Fin s) ℂ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ W : Fin 2 → Matrix (Fin b) (Fin b) ℂ,
    (∀ i, (W i).PosDef) ∧ dominatedChannel k
    (fun i => tensorPowerMat (A i) n ⊗ₖ W i)
    (fun i => tensorPowerMat (B i) m ⊗ₖ W i)

variable {e s n m : ℕ} [NeZero e] [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}

theorem memory_short_transfer [NeZero r]
    {J : Matrix (Fin d) (Fin r) ℂ} {F : Fin 2 → Matrix (Fin d) (Fin r) ℂ}
    {L : Matrix (Fin e) (Fin s) ℂ} {G : Fin 2 → Matrix (Fin e) (Fin s) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (hj : Jᴴ * J = 1) (hf : ∀ i, X i * F i = J)
    (hw : ∀ x, (∀ i, ∃ z, X i *ᵥ z = x) → J *ᵥ (Jᴴ *ᵥ x) = x)
    (hl : Lᴴ * L = 1) (hg : ∀ i, Y i * G i = L)
    (ht : ∀ x, (∀ i, ∃ z, Y i *ᵥ z = x) → L *ᵥ (Lᴴ *ᵥ x) = x)
    (h : ViaMemory k (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    sharedFactor k n m (fun i => (Jᴴ * F i)⁻¹) (fun i => (Lᴴ * G i)⁻¹) := by
  obtain ⟨P,hP⟩ := layer_support_pair X hx
  obtain ⟨Q,hQ⟩ := layer_support_pair Y hy
  obtain ⟨b,hb,R,Z,H,c,C,hz⟩ := loss_frame_exists hd hn
  let _ : NeZero b := ⟨hb.ne'⟩
  have h1 := loss_tower hP hj hf (layer_intersection hP hw) hz n
  have h2 := loss_tower hQ hl hg (layer_intersection hQ ht) hz m
  obtain ⟨Ψ,hr,htr⟩ := loss_order_transfer
    (fun i => (tensorPowerMat_posSemidef (hx i) n).kronecker (hd i))
    (fun i => (tensorPowerMat_posSemidef (hy i) m).kronecker (hd i))
    h1 h2 ((memory_rank_iff _ _ _).mp h)
  refine ⟨b,hb,fun i => ((Z i)ᴴ * H i)⁻¹,?_,Ψ,hr,?_⟩
  · exact fun i => (layer_solution_pd (hd i) (hz.2.1 i) (loss_frame_inj hz i)).inv
  · intro i
    have ht' := htr i
    rw [loss_inverse_tensor hx hd hj hf hz n i,
      loss_inverse_tensor hy hd hl hg hz m i] at ht'
    exact ht'

end QuantumCommon
