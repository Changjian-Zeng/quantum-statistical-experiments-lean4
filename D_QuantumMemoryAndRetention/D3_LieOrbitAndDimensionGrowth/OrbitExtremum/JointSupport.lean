import ReturnSupport
import ReturnChannel
import RealOrbit

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory Module
open scoped MatrixOrder ComplexOrder
variable {d h k : ℕ} {X : Fin h → Space d}

theorem shared_cover {P Q : Space d} (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin)
    {V : Space d} (hv : V * Q = Q) : V * P = P := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨u,hu⟩ := h (LinearMap.mem_range_self P.mulVecLin (Pi.single j 1))
  rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply] at hu
  rw [← mulVec_mulVec,← hu,mulVec_mulVec,hv]

theorem shared_posDef {Z : Space k} (hz : Z.PosSemidef) (hr : k ≤ Z.rank) : Z.PosDef := by
  have full : LinearMap.range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top,finrank_pi,Fintype.card_fin]
    exact le_antisymm ((rank_le_card_width Z).trans_eq (Fintype.card_fin _)) hr
  rw [hz.posDef_iff_mulVec_injective]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := Z.mulVecLin)).mpr
    (LinearMap.range_eq_top.mp full)

theorem shared_frame (hx : ∀ i, IsQuantumState (X i)) (a : Fin h)
    (hs : ∀ i, LinearMap.range (X i).mulVecLin = LinearMap.range (X a).mulVecLin) :
    ∃ (k : ℕ) (J : Matrix (Fin d) (Fin k) ℂ) (Z : Fin h → Space k),
      Jᴴ * J = 1 ∧ k = (X a).rank ∧ (∀ i, IsFaithfulState (Z i)) ∧
      ∀ i, X i = J * Z i * Jᴴ := by
  obtain ⟨k,_,J,hJ,hp,hw⟩ := steady_frame (hx a)
  let Z (i : Fin h) := Jᴴ * X i * J
  have cover (i : Fin h) : J * Jᴴ * X i = X i := shared_cover (hs i).le hw
  have rep (i : Fin h) : X i = J * Z i * Jᴴ := by
    have dual : X i * (J * Jᴴ) = X i := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose,(hx i).1.isHermitian.eq] using
        congrArg Matrix.conjTranspose (cover i)
    rw [show Z i = Jᴴ * X i * J from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,cover i,
      Matrix.mul_assoc,dual]
  have lower : k ≤ (X a).rank := by
    have q := memory_factor_rank Jᴴ (X a) J
    rwa [rank_of_isUnit _ hp.isUnit,Fintype.card_fin] at q
  have upper (i) : (X i).rank ≤ (Z i).rank :=
    (congrArg Matrix.rank (rep i)).trans_le (memory_factor_rank _ _ _)
  have dim : k = (X a).rank :=
    le_antisymm lower ((upper a).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin k)))
  refine ⟨k,J,Z,hJ,dim,fun i => ⟨?_,?_⟩,rep⟩
  · have hi : (X i).rank = (X a).rank := by rw [Matrix.rank,Matrix.rank,hs i]
    exact shared_posDef ((hx i).1.conjTranspose_mul_mul_same J)
      (dim.trans_le (hi.ge.trans (upper i)))
  · unfold Z
    rw [trace_mul_cycle,cover i,(hx i).2]

end LieMemory
