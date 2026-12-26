import QuantumCommon.SpinTransfer

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {G : Type} [Fintype G] [DecidableEq G]

theorem spin_near_zero {X Y : Matrix G G ℂ} (h : spinNear X Y 0) : X = Y := by
  obtain ⟨_,hd,he⟩ := h
  have hv (i : G) : hd.eigenvalues i = 0 := by
    have hl : |hd.eigenvalues i| ≤ ∑ j, |hd.eigenvalues j| :=
      Finset.single_le_sum (f := fun j => |hd.eigenvalues j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact abs_nonpos_iff.mp (by linarith)
  apply sub_eq_zero.mp
  rw [hd.spectral_theorem]
  have hv' : Complex.ofReal ∘ hd.eigenvalues = (fun _ => 0) := by ext i; simp [hv]
  change hd.eigenvectorUnitary.val * diagonal (Complex.ofReal ∘ hd.eigenvalues) *
    hd.eigenvectorUnitary.valᴴ = 0
  rw [hv',Matrix.diagonal_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem spin_zero_self (X : Matrix G G ℂ) : spinNear X X 0 := by
  have hz : (X-X).IsHermitian := by rw [sub_self]; exact Matrix.isHermitian_zero
  exact ⟨rfl,hz,spin_half_of_part X X hz rfl
    ⟨0,Matrix.PosSemidef.zero,by simp,by simp⟩⟩

def spinDirect (U : Matrix G G ℂ) (hu : Uᴴ * U = 1) : CPTPMap G G where
  krausLen := 1
  kraus := fun _ => U
  trace_preserving := by simp [hu]

theorem spin_direct_apply (U X : Matrix G G ℂ) (hu : Uᴴ * U = 1) :
    (spinDirect U hu).apply X = U * X * Uᴴ := by
  change (∑ _ : Fin 1, U * X * Uᴴ) = _
  rw [Fintype.sum_unique]

theorem spin_shared_conflict (X U : Matrix G G ℂ) (hu : Uᴴ * U = 1)
    (hne : X ≠ U * X * Uᴴ) :
    let Y := fun b : Bool => if b then U * X * Uᴴ else X
    (∀ b, ∃ K : CPTPMap G G, (∀ j, (K.kraus j).rank ≤ Fintype.card G) ∧
      spinNear (K.apply X) (Y b) 0) ∧
      ¬ spinTask (Fintype.card G) (fun _ => X) Y (fun _ => 0) := by
  intro Y
  constructor
  · rintro (_|_)
    · refine ⟨spinDirect 1 (by simp),fun j => Matrix.rank_le_card_width _,?_⟩
      simpa [spin_direct_apply,Y] using spin_zero_self X
    · refine ⟨spinDirect U hu,fun j => Matrix.rank_le_card_width _,?_⟩
      simpa [spin_direct_apply,Y] using spin_zero_self (U * X * Uᴴ)
  · rintro ⟨K,_,h⟩
    exact hne ((spin_near_zero (h false)).symm.trans (spin_near_zero (h true)))

end QuantumCommon
