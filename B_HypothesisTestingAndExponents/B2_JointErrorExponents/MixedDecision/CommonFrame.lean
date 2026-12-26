import JoinedFrames
import FrameRestriction

noncomputable section
namespace MultipleDecisions
open Matrix Real
open scoped MatrixOrder ComplexOrder
variable {H J I : Type} {K : I → Type} [Fintype H] [Fintype J] [DecidableEq H]
  [DecidableEq J] {A E P : Matrix H H ℂ} {F : Matrix H J ℂ} {a : ℝ}

theorem frame_replacement (h : FrameSpan F P) (ha : A.PosSemidef) (red : Commute P A)
    (hn : 0 ≤ a) (cap : (a • (1:Matrix H H ℂ) - P*A*P).PosSemidef)
    (he : E.PosSemidef) (eff : (1-E).PosSemidef) :
    ‖(E * (A * P - A * (F * Fᴴ))).trace‖ ≤
      a * √(Fintype.card H : ℝ) * √((1 - Fᴴ * F)^2).trace.re := by
  have r := ha.mul_mul_conjTranspose_same P
  rw [h.hermitian.eq] at r
  have z := frame_effect (P - F * Fᴴ) hn r cap he eff
  have m : E * (P * A * P) * (P - F * Fᴴ) = E * (A * P - A * (F * Fᴴ)) := by
    rw [red.eq,Matrix.mul_assoc A,h.square,Matrix.mul_assoc E,Matrix.mul_assoc A,
      Matrix.mul_sub,h.square,(frame_cross h).1,Matrix.mul_sub]
  rw [m,(frame_error_hermitian h).eq,← sq] at z
  exact z.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (frame_square_bound h)) (by positivity))

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {U : ∀ i, Matrix H (K i) ℂ}

theorem joined_replacement (h : FrameSpan (joinFrame U) P)
    (hu : ∀ i, (U i)ᴴ * U i = 1) (ha : A.PosSemidef) (red : Commute P A)
    (hn : 0 ≤ a) (cap : (a • (1:Matrix H H ℂ) - P*A*P).PosSemidef)
    (he : E.PosSemidef) (eff : (1-E).PosSemidef) :
    ‖(E * (A * P - ∑ i, A * frameBlock U i)).trace‖ ≤
      a * √(Fintype.card H : ℝ) * √(blockCross U) := by
  have z := frame_replacement h ha red hn cap he eff
  rwa [frame_gram_cross hu,frame_join_sum,Matrix.mul_sum] at z

theorem common_frame (hu : ∀ i, (U i)ᴴ * U i = 1)
    (ha : A.PosSemidef) (hn : 0 ≤ a)
    (d : ∀ i, K i → ℝ) (hd : ∀ i j, d i j ≤ a)
    (hv : ∀ i, A * U i = U i * diagonal (fun j => (d i j : ℂ))) :
    ∃ P : Matrix H H ℂ, FrameSpan (joinFrame U) P ∧ Commute P A ∧
      (a • (1:Matrix H H ℂ) - P*A*P).PosSemidef ∧
      (∑ i, ∑ j, ‖(P - ∑ k, frameBlock U k) i j‖^2) ≤ blockCross U ∧
      ∀ E : Matrix H H ℂ, E.PosSemidef → (1-E).PosSemidef →
        ‖(E * (A * P - ∑ i, A * frameBlock U i)).trace‖ ≤
          a * √(Fintype.card H : ℝ) * √(blockCross U) := by
  obtain ⟨P,h,_⟩ := frame_span_exists (joinFrame U)
  let e := fun j : Σ i, K i => d j.1 j.2
  have cols (i : H) (j : Σ i, K i) : (A * joinFrame U) i j = joinFrame U i j * (e j : ℂ) := by
    change (A * U j.1) i j.2 = U j.1 i j.2 * _
    rw [hv,mul_diagonal]
  have red := frame_cut_reduces h ha.isHermitian cols
  have cap := frame_cut_cap h hn ha.isHermitian cols (fun j => hd j.1 j.2)
  refine ⟨P,h,red,cap,?_,fun _ he eff => joined_replacement h hu ha red hn cap he eff⟩
  have r := frame_sum_bound h
  rw [frame_join_sum,← frame_hs_sum] at r
  have c : (1 - (joinFrame U)ᴴ * joinFrame U).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  rw [← frame_hs_sum] at r
  rw [c.eq,← sq,frame_gram_cross hu] at r
  rw [← frame_hs_sum]
  exact r

end MultipleDecisions
