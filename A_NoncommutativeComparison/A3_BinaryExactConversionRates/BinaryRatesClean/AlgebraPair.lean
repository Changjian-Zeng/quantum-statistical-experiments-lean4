import RegularPair
import CenterMass

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {x : O → Sq I} {Z : Fin 2 → Sq I}

theorem center_div_mem {S : Submodule ℂ (Sq I)} {M Y : Sq I} (unit : IsUnit M)
    (stable : ∀ A ∈ S, A * M ∈ S) (hy : Y * M ∈ S) : Y ∈ S := by
  let f : S →ₗ[ℂ] S :=
    { toFun := fun A => ⟨A.val * M,stable _ A.property⟩
      map_add' := fun A B => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun c A => Subtype.ext (Matrix.smul_mul c A.val M) }
  have inj : Function.Injective f := by
    intro A B eq
    apply Subtype.ext
    exact unit.mul_right_cancel (congrArg Subtype.val eq)
  obtain ⟨A,eq⟩ := LinearMap.surjective_of_injective inj (⟨Y*M,hy⟩ : S)
  have e : A.val = Y := unit.mul_right_cancel (congrArg Subtype.val eq)
  exact e ▸ A.property

theorem center_conjugate_mem (hx : BasisOrtho x)
    (h1 : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x))
    (hm : ∀ {A B}, A ∈ Submodule.span ℂ (Set.range x) → B ∈ Submodule.span ℂ (Set.range x) →
      A*B ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {A}, A ∈ Submodule.span ℂ (Set.range x) → Aᴴ ∈ Submodule.span ℂ (Set.range x))
    {Y : Sq I} (hy : Y ∈ Submodule.span ℂ (Set.range x)) :
    center_scale x * Y * center_scale x ∈ Submodule.span ℂ (Set.range x) := by
  have gen (j : O) : x j ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self j)
  have mem : center_mass x ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.sum_mem _ fun i _ => hm (gen i) (hs (gen i))
  have bc := center_scale_commute hx h1 (fun i => hm hy (gen i)) (fun i => hm (hs hy) (gen i))
  have mc : center_mass x * center_scale x = center_scale x * center_mass x :=
    center_scale_comm_of h1 rfl
  apply center_div_mem (center_pos h1).isUnit (fun _ e => hm e mem)
  rw [← bc,Matrix.mul_assoc (Y * center_scale x),← mc,← Matrix.mul_assoc _ (center_mass x),
    Matrix.mul_assoc Y,Matrix.mul_assoc Y,center_scale_norm h1,Matrix.mul_one]
  exact hy

theorem canonical_pair (hx : BasisOrtho x)
    (h1 : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x))
    (hm : ∀ {A B}, A ∈ Submodule.span ℂ (Set.range x) → B ∈ Submodule.span ℂ (Set.range x) →
      A*B ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {A}, A ∈ Submodule.span ℂ (Set.range x) → Aᴴ ∈ Submodule.span ℂ (Set.range x))
    (hz : ∀ i, Z i ∈ Submodule.span ℂ (Set.range x)) :
    let X := fun i => leftRep x (center_scale x * Z i * center_scale x)
    Exact Z X ∧ Exact X Z ∧ ((∀ i, IsQuantumState (Z i)) → ∀ i, IsQuantumState (X i)) := by
  have gen (j : O) : x j ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self j)
  exact regular_pair hx (center_scale_herm x) (center_scale_norm h1)
    (fun i => (center_scale_commute hx h1 (fun j => hm (hz i) (gen j))
      (fun j => hm (hs (hz i)) (gen j))).symm)
    (fun i j => hm (center_conjugate_mem hx h1 hm hs (hz i)) (gen j))

end RegularBridge
#print axioms RegularBridge.center_div_mem
#print axioms RegularBridge.center_conjugate_mem
#print axioms RegularBridge.canonical_pair
