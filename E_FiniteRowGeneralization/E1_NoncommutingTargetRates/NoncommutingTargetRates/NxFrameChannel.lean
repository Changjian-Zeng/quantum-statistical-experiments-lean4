import NxRebase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O R : Type} [Fintype D] [Fintype I] [Fintype O] [Fintype R]
    [DecidableEq D] [DecidableEq I] [DecidableEq O] [DecidableEq R]


omit [Fintype D] in
theorem frame_identity (m : ℕ) (I : Type) [DecidableEq I] :
    FrameMat m I (1:Sq D) = 1 := by
  exact (floor_tensor_const (1:Sq D) (1:Sq I) m).trans (many_space_one m I)

omit [Fintype U] [DecidableEq D] in
theorem frame_gram (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] (V : Matrix D U ℂ)
    (hv : Vᴴ * V = 1) : (FrameMat m I V)ᴴ * FrameMat m I V = 1 := by
  rw [frame_star,box_mul]
  simp only [hv,Matrix.one_mul]
  exact frame_identity m I

omit [Fintype D] [DecidableEq U] in
theorem frame_rows (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] (V : Matrix D U ℂ)
    (hv : V * Vᴴ = 1) : FrameMat m I V * (FrameMat m I V)ᴴ = 1 := by
  rw [frame_star,box_mul]
  simp only [hv,Matrix.one_mul]
  exact frame_identity m I

theorem iso_channel (V : Matrix D U ℂ) (hv : Vᴴ * V = 1) :
    ∃ L : CPTPMap U D, ∀ X, L.apply X = V * X * Vᴴ := by
  refine ⟨CPTPMap.mk (CPMap.mk 1 (fun _ => V)) ?_,?_⟩
  · exact (Fintype.sum_unique (fun _ : Fin 1 => Vᴴ * V)).trans hv
  · exact fun X => Fintype.sum_unique (fun _ : Fin 1 => V * X * Vᴴ)

theorem frame_unitary_channel (V : Matrix D U ℂ) (hc : Vᴴ * V = 1) (hr : V * Vᴴ = 1)
    (A : Super m D I O) (ha : QCert.channel (ActionMap A)) :
    QCert.channel (ActionMap (ExtendSlots (RebaseSlot V) A)) := by
  obtain ⟨F,hF⟩ := (channel_iff_kraus _).mp ha
  obtain ⟨G,hG⟩ := iso_channel _ (frame_gram m I V hc)
  obtain ⟨H,hH⟩ := iso_channel (FrameMat m O V)ᴴ (by rw [conjTranspose_conjTranspose,frame_rows m O V hr])
  refine (channel_iff_kraus _).mpr ⟨H.comp (F.comp G),fun X => ?_⟩
  rw [CPTPMap.comp_apply,CPTPMap.comp_apply,hH,hF,hG,conjTranspose_conjTranspose,frame_rebase]

end NoncommutingTargetRates
