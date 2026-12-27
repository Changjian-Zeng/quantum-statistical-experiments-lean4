import InteriorStates
import ProbeBoundary

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {T I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {X : T → Sq I} {Y : T → Sq J} {τ : Sq I} {σ : Sq J}

theorem mixed_order (hx : ∀ i, IsQuantumState (X i)) (hτ : IsFaithfulState τ)
    (b c : Set.Ioo (0:ℝ) 1) (le : b ≤ c) :
    reaches (mass (inside hx hτ b)) (mass (inside hx hτ c)) := by
  rcases le.eq_or_lt with e|k
  · rw [e]
    exact (reaches_law T).refl _
  have p : b.val / c.val ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos b.property.1 c.property.1,(div_lt_one c.property.1).mpr k⟩
  obtain ⟨Φ,hΦ⟩ := mixedRows_channel hτ.isQuantumState p
  have h : Exact (mixedRows X τ c.val) (mixedRows (mixedRows X τ c.val) τ (b.val / c.val)) :=
    ⟨Φ,fun i => hΦ _ (mixedRows_faithful hx hτ c.property i).isQuantumState⟩
  rw [mixedRows_comp,div_mul_cancel₀ _ c.property.1.ne'] at h
  exact h

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem mixed_same_iff (X : T → Sq I) (τ : Sq I) (b : Set.Ioo (0:ℝ) 1) (i j : T) :
    mixedRows X τ b.val i = mixedRows X τ b.val j ↔ X i = X j := by
  simp only [mixedRows,add_left_inj]
  constructor
  · intro h
    have e := congrArg (fun A : Sq I => b.val⁻¹ • A) h
    simpa only [inv_smul_smul₀ b.property.1.ne'] using e
  intro h
  rw [h]

theorem inside_respects (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ) (b c : Set.Ioo (0:ℝ) 1) :
    Respects (inside hx hτ b) (inside hy hσ c) ↔ ∀ i j, X i = X j → Y i = Y j := by
  constructor
  · intro h i j e
    exact (mixed_same_iff Y σ c i j).mp (h i j ((mixed_same_iff X τ b i j).mpr e))
  intro h i j e
  exact (mixed_same_iff Y σ c i j).mpr (h i j ((mixed_same_iff X τ b i j).mp e))

end PacketSystems
