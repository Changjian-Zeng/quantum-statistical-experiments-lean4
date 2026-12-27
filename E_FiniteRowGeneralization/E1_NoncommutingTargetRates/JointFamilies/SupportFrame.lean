import QuantumCommon.IndexEntireFrameSupport
import QuantumCommon.Transport

/-! Reversible faithful coordinates on the common support of a family of states. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

variable {I τ : Type} [Fintype I] [DecidableEq I] [Nonempty τ] {X : τ → Sq I}

/-- One common pair of channels realizes the family in its exact support dimension. -/
theorem row_support_dimension (hx : ∀ i, IsQuantumState (X i))
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) :
    ∃ (d : ℕ) (Z : τ → Sq (Fin d)), (∀ i, IsFaithfulState (Z i)) ∧ Exact X Z ∧ Exact Z X ∧
      0 < d ∧ (∀ i, d = (X i).rank) ∧ (∀ i j, X i = X j ↔ Z i = Z j) := by
  obtain ⟨u⟩ := ‹Nonempty τ›
  obtain ⟨H,f,g,a,V,hv,hr,_,xv,vx,_,_⟩ := index_support_frame u hx
    (fun i j => domain_of_range (hx i).1 (hx j).1 (he i j).le)
  let e : Fin (Fintype.card H) ≃ H := (Fintype.equivFin H).symm
  let Z := fun i => (V i).submatrix e e
  have hz (i : τ) : IsFaithfulState (Z i) :=
    ⟨(hv i).1.submatrix e.injective, (e.sum_comp (fun k => V i k k)).trans (hv i).2⟩
  have xz : Exact X Z := (common_relabel_iff (Equiv.refl I) e X V).mp xv
  have zx : Exact Z X := (common_relabel_iff e (Equiv.refl I) V X).mp vx
  refine ⟨Fintype.card H,Z,hz,xz,zx,Fintype.card_pos,hr,?_⟩
  obtain ⟨T,hT⟩ := xz
  obtain ⟨U,hU⟩ := zx
  intro i j
  exact ⟨fun h => (hT i).symm.trans ((congrArg T.apply h).trans (hT j)),
    fun h => (hU i).symm.trans ((congrArg U.apply h).trans (hU j))⟩

/-- Compression and re-embedding are exact simultaneously for every label. -/
theorem row_support_frame (hx : ∀ i, IsQuantumState (X i))
    (he : ∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) :
    ∃ (d : ℕ) (Z : τ → Sq (Fin d)), (∀ i, IsFaithfulState (Z i)) ∧ Exact X Z ∧ Exact Z X := by
  obtain ⟨d,Z,hz,xz,zx,_⟩ := row_support_dimension hx he
  exact ⟨d,Z,hz,xz,zx⟩

end QuantumCommon
