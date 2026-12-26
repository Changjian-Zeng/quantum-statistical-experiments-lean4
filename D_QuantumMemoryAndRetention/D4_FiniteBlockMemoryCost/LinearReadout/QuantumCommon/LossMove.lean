import QuantumCommon.LossFrame
import QuantumCommon.CarryChannel
import QuantumCommon.CarrySupport
import QuantumCommon.AngleLoss
import QuantumCommon.OrderLoss

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {ο : Type} [Fintype ο] [DecidableEq ο]
variable {β : Type} [Fintype β] [DecidableEq β]

variable {X S : Fin 2 → Matrix ι ι ℂ} {U F : Fin 2 → Matrix ι τ ℂ}
    {A : Matrix ι ι ℂ}

variable {Y T : Fin 2 → Matrix ο ο ℂ} {V G : Fin 2 → Matrix ο β ℂ}
    {B : Matrix ο ο ℂ}

theorem loss_transport [Nonempty τ] (Φ : CPTPMap ι ο)
    (hx : ∀ i, (X i).PosSemidef) (hu : lossFrame X S U F c A)
    (hv : lossFrame Y T V G c B) (he : ∀ i, Φ.apply (X i) = Y i) :
    ∀ i j, Φ.kraus j * U i = V i * ((V 0)ᴴ * Φ.kraus j * U 0) := by
  have hs (i j) : T i * (Φ.kraus j * U i) = Φ.kraus j * U i := by
    calc
      _ = T i * Φ.kraus j * S i * U i := by
        rw [Matrix.mul_assoc _ (S i),loss_support hu,Matrix.mul_assoc]
      _ = _ := by rw [carry_support Φ hx hu.1 hv.1 he,Matrix.mul_assoc,loss_support hu]
  have hc := loss_positive hu
  have hi : T 1 * T 1 = T 1 := by
    obtain ⟨H,hH⟩ := (hv.1 1).2.2
    conv => lhs; rhs; rw [← hH]
    rw [← Matrix.mul_assoc,(hv.1 1).2.1,hH]
  have ht := kraus_overlap_eq Φ (U 0) (U 1) (T 0) (T 1) c hc hu.2.2.1
    (loss_gram hu).1 (loss_gram hu).2 (hv.1 0).1 (hv.1 1).1
    hi (loss_top_le hv hc) (hs 0) (hs 1)
  intro i j
  obtain ⟨h1,h2⟩ := ht j
  obtain ⟨_,_,_,ht1,hne,hg,hb,_⟩ := hv
  rw [hg] at h2
  have h0 := top_full_columns hb hne _ h2
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (V 0)ᴴ] at h0
  fin_cases i
  · exact h0.symm
  · change Φ.kraus j * U 1 = V 1 * _
    rw [h1,← ht1,Matrix.mul_assoc,h0]

theorem loss_channel_mono (Φ : CPTPMap ι ο) {M N : Matrix ι ι ℂ}
    (h : M ≤ N) : Φ.apply M ≤ Φ.apply N := by
  rw [← sub_nonneg,← Φ.apply_sub]
  exact (Φ.apply_posSemidef (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).nonneg

/-- One compressed instrument transports both shorted rows. -/
theorem loss_order_transfer [Nonempty τ]
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hu : lossFrame X S U F c A) (hv : lossFrame Y T V G c B)
    (h : RankExact k X Y) :
    ∃ Ψ : CPTPMap τ β, (∀ j, (Ψ.kraus j).rank ≤ k) ∧
      ∀ i, Ψ.apply ((U i)ᴴ * F i)⁻¹ ≤ ((V i)ᴴ * G i)⁻¹ := by
  obtain ⟨Φ,hr,he⟩ := h
  obtain ⟨Ψ,hs,ht⟩ := carry_channel_pair Φ U V hu.2.2.1 hv.2.2.1 hr
    (loss_transport Φ hx hu hv he)
  refine ⟨Ψ,hs,fun i => ?_⟩
  apply (shorted_order_iff (hy i) (hv.2.1 i) (loss_frame_inj hv i)).mp
  rw [ht]
  exact (loss_channel_mono Φ (shorted_order_le (hx i) (hu.2.1 i) (loss_frame_inj hu i))).trans
    (he i).le

end QuantumCommon
