import InteriorSpectrum
import InteriorProtocols

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon CongruentForms
open OrderFamily Filter Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1100000
open CatalystCenterPetz
open scoped ENNReal
variable {T I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] {X : T → Sq I} {Y : T → Sq J}
    {τ : Sq I} {σ : Sq J}

variable [Fintype T] [DecidableEq T] [Nonempty T]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)

omit [DecidableEq T] in
include hx hy hτ hσ in
theorem unmatched_rate (q : ¬ ∀ i j, X i = X j → Y i = Y j) :
    freeRate X Y = 0 := by
  rw [free_rate_interior hx hy hτ hσ,interiorRate]
  have f (b t : Set.Ioo (0:ℝ) 1) :
      asymptoticRateOf (plainBlocks (mixedRows X τ t) (mixedRows Y σ b)) = 0 :=
    incompatible_rate ((inside_respects hx hy hτ hσ t b).not.mpr q)
  let _ : Nonempty (Set.Ioo (0:ℝ) 1) := ⟨middle⟩
  simp only [f,iSup_const,iInf_const]

theorem interior_criterion :
    WeakApprox X Y ↔ ∃ e : ∀ i j, X i = X j → Y i = Y j,
      ∀ g : spectrum (inside hx hτ middle),
        (⨆ t, spectralValue (targetPath hx hy hτ hσ e t) g) ≤
          ⨆ t, spectralValue (sourcePath hx hτ t) g := by
  rw [weak_iff_free_rate hx hy]
  constructor
  · intro h
    have e : ∀ i j, X i = X j → Y i = Y j := by
      by_contra q
      rw [unmatched_rate hx hy hτ hσ q] at h
      exact one_pos.not_ge h
    exact ⟨e,by simpa only [one_mul] using (spectral_interior hx hy hτ hσ e 1).mp h⟩
  · rintro ⟨e,h⟩
    apply (spectral_interior hx hy hτ hσ e 1).mpr
    simpa only [one_mul] using h

theorem fixed_formula (j : T)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    anchorRate X Y j = ⨅ b : Set.Ioo (0:ℝ) 1, ⨆ t : Set.Ioo (0:ℝ) 1,
      arcInf (inside hx hτ t) (inside hy hσ b) :=
  (anchor_rate_line hx hy j hs).1.trans (interior_formula hx hy hτ hσ)

end PacketSystems
