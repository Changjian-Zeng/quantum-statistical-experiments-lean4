import QuantumCommon.Core
import Base

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker

theorem row_event_nonneg {J : Type} {A : Sq J} (ha : A.PosSemidef) (u : J) :
    0 ≤ (A u u).re :=
  (Complex.nonneg_iff.mp (ha.diag_nonneg (i := u))).1

/-- Restrict the output to the event at one fixed coordinate. The
resulting positive map is shared by all labels of the experiment. -/
theorem row_event_cut {I J H τ : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H}
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    (u : J) (hz : ∀ i, (Z i).PosSemidef) :
    ∃ T : Sq (I × H) →ₗ[ℂ] Sq H, (∀ M, M.PosSemidef → (T M).PosSemidef) ∧
      ∀ i, T (X i ⊗ₖ K i) = (Z i u u).re • K i := by
  obtain ⟨Φ,hΦ⟩ := h
  let v : H → J × H := fun a => (u,a)
  let E : Sq (J × H) →ₗ[ℂ] Sq H :=
    { toFun := fun M => M.submatrix v v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨E.comp Φ.toLinearMap, fun _ hm => (Φ.apply_posSemidef hm).submatrix v, ?_⟩
  intro i
  change (Φ.apply (X i ⊗ₖ K i)).submatrix v v = _
  have e : ((Z i u u).re : ℂ) = Z i u u :=
    Complex.ext rfl (Complex.nonneg_iff.mp ((hz i).diag_nonneg (i := u))).2
  rw [hΦ i]
  ext a b
  change Z i u u * K i a b = (Z i u u).re • K i a b
  rw [Complex.real_smul, e]

end QuantumCommon
