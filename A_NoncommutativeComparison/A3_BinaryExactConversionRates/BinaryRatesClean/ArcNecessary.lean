import SquareClosure
noncomputable section
namespace ArcForms
open SlopeForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

theorem strict_square (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (nn : 0 ≤ R)
    (p : ∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) :
    SquareRate Z B R := by
  apply square_of_lower hz hnz nn
  rintro _ ⟨u,v,hu,hv,d,rfl⟩
  by_contra! lt
  obtain ⟨x,l,t⟩ := exists_between lt
  have a : 0 ≤ x := (div_nonneg ((atG_read hz hnz).nonneg hz hu hv) d.le).trans l.le
  exact l.not_ge ((le_div_iff₀ d).mpr (square_eventual hz hy hnz hny (p x a t) u v hu hv))

variable [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hnz hny h₀ h₁ hm

include hz hy

theorem strict_empty_iff (u : Charts Z) [IsEmpty u.F] (nn : 0 ≤ R) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) ↔ SquareRate Z B R :=
  ⟨strict_square hz hy hnz hny nn,fun sq _ => rate_empty hz hy hnz hny h₀ h₁ sq hm u⟩

theorem rates_empty_iff (u : Charts Z) [IsEmpty u.F] :
    (∀ r : ℝ, 0 ≤ r → EventuallyFloor (plainBlocks Z B) r) ↔ squareValues Z B = ∅ := by
  refine ⟨?_,all_empty hz hy hnz hny h₀ h₁ hm u⟩
  intro h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let a := max x 0 + 1
  have p : 0 ≤ a := add_nonneg (le_max_right _ _) zero_le_one
  have k : x < a := (le_max_left x 0).trans_lt (lt_add_one _)
  exact k.not_ge (square_lower (square_eventual hz hy hnz hny (h a p)) hx)

end ArcForms
#print axioms ArcForms.strict_square
#print axioms ArcForms.strict_empty_iff
#print axioms ArcForms.rates_empty_iff
