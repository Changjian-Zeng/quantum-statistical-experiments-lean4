import QuantumCommon.ArcTaylorOrbitHull
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! The distinct eigenvalues of a Hermitian member are bounded in
number by the dimension of the algebra, via the minimal polynomial. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Sq I} {S : StarSubalgebra ℂ (Sq I)}

private theorem arcOrbit_degree {T : Subalgebra ℂ (Sq I)} (hm : D ∈ T) :
    (minpoly ℂ D).natDegree ≤ Module.finrank ℂ T := by
  have he : minpoly ℂ D = minpoly ℂ (⟨D,hm⟩ : T) :=
    minpoly.algHom_eq (A := ℂ) T.val (fun _ _ h => Subtype.ext h) ⟨D,hm⟩
  rw [he]
  exact minpoly.natDegree_le _

private theorem arcOrbit_root (hd : D.IsHermitian) (i : I) :
    (minpoly ℂ D).IsRoot (hd.eigenvalues i : ℂ) := by
  have hs : (hd.eigenvalues i : ℂ) ∈ spectrum ℂ D := by
    rw [hd.spectrum_eq_image_range]
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [← minpoly.algEquiv_eq Matrix.toLinAlgEquiv' D]
  change (minpoly ℂ D.toLin').IsRoot _
  rw [← Module.End.hasEigenvalue_iff_isRoot,Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin']
  exact hs

private theorem arcOrbit_card_degree (hd : D.IsHermitian) :
    (Finset.univ.image hd.eigenvalues).card ≤ (minpoly ℂ D).natDegree := by
  classical
  have hp : minpoly ℂ D ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  let s := (minpoly ℂ D).roots
  have h : (Finset.univ.image hd.eigenvalues).card ≤ s.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun x : ℝ => (x : ℂ)) ?_ Complex.ofReal_injective.injOn
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (arcOrbit_root hd i))
  exact h.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))

theorem arcOrbit_card (hd : D.IsHermitian) (hm : D ∈ S) :
    (Finset.univ.image hd.eigenvalues).card ≤ Module.finrank ℂ S :=
  (arcOrbit_card_degree hd).trans (arcOrbit_degree (T := S.toSubalgebra) hm)

theorem arcOrbit_tensor_card {n : ℕ} {A : Sq (Fin n → I)}
    (ha : A.IsHermitian) (hm : A ∈ arcOrbit I n) :
    (Finset.univ.image ha.eigenvalues).card ≤ (n+1)^(Fintype.card I ^ 2) :=
  (arcOrbit_card ha hm).trans (arcOrbit_finrank I n)

end QuantumCommon
