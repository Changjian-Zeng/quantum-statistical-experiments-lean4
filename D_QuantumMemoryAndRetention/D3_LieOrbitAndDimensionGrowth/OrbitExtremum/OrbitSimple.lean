import OrbitTensorSpectrum
import OrbitNil
import OrbitMultiplicity
import OrbitUnits

noncomputable section
namespace LieMemory
open Matrix Module
variable {d m : ℕ} {P : Submodule ℂ (TensorVec d m)} {ι : Type}

def fullRestriction (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P) :
    Space d →ₗ[ℂ] End ℂ P where
  toFun X := (tensorAction m X).restrict (keep X)
  map_add' X Y := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorAction m (X + Y) x.val = tensorAction m X x.val + tensorAction m Y x.val
    rw [map_add,LinearMap.add_apply]
  map_smul' r X := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorAction m (r • X) x.val = r • tensorAction m X x.val
    rw [map_smul,LinearMap.smul_apply]

theorem full_bracket (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    (X Y : Space d) :
    fullRestriction keep (X * Y - Y * X) =
      fullRestriction keep X * fullRestriction keep Y -
      fullRestriction keep Y * fullRestriction keep X := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (tensor_commutator (m := m) X Y) x.val

theorem full_closure [Fintype ι] (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    (b : Basis ι ℂ (Space d)) : bracketSpan (fun i => fullRestriction keep (b i)) := by
  intro i j
  rw [← full_bracket keep (b i) (b j), ← b.sum_repr (b i * b j - b j * b i), map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

theorem full_irreducible [Fintype ι] (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    (b : Basis ι ℂ (Space d))
    (irr : ∀ U : Submodule ℂ P, (∀ X : Space d, ∀ x ∈ U,
      (tensorAction m X).restrict (keep X) x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∀ U : Submodule ℂ P, (∀ i, ∀ x ∈ U,
      fullRestriction keep (b i) x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U stable
  apply irr U
  intro X x hx
  change fullRestriction keep X x ∈ U
  rw [← b.sum_repr X,map_sum,LinearMap.sum_apply]
  apply U.sum_mem
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  exact U.smul_mem _ (stable i x hx)

theorem full_frequencies (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    (b : Basis ι ℂ (Space d)) (Z : Space d) (ω : ι → ℝ)
    (fr : ∀ i, Z * b i - b i * Z = (ω i : ℂ) • b i) :
    frequency (fullRestriction keep Z) (fun i => fullRestriction keep (b i)) ω := by
  intro i
  rw [← full_bracket,fr,map_smul]

theorem full_commute (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    {X Y : Space d} (com : Commute X Y) :
    Commute (fullRestriction keep X) (fullRestriction keep Y) := by
  apply sub_eq_zero.mp
  rw [← full_bracket,com.eq,sub_self,map_zero]

theorem tensor_simple_dimension (m : ℕ) (P : Submodule ℂ (TensorVec d m)) (hp : P ≠ ⊥)
    (keep : ∀ X : Space d, ∀ x ∈ P, tensorAction m X x ∈ P)
    (irr : ∀ U : Submodule ℂ P, (∀ X : Space d, ∀ x ∈ U,
      (tensorAction m X).restrict (keep X) x ∈ U) → U = ⊥ ∨ U = ⊤) :
    finrank ℂ P ≤ (m+1)^(d*(d-1)/2) := by
  obtain ⟨Z,b,ω,hz,mono,fr,com,count,nil⟩ := unit_basis d
  obtain ⟨lo,hi,bd,_,top⟩ := restricted_spectrum hz hp (keep Z)
  rw [← count]
  exact simple_dimension (m := m) (full_closure keep b) mono
    (full_frequencies keep b Z ω fr) bd top
    (fun i hi j hj => full_commute keep (com i hi j hj))
    (fun i hi => restricted_nil (nil i hi) (keep (b i)))
    (full_irreducible keep b irr)

end LieMemory
