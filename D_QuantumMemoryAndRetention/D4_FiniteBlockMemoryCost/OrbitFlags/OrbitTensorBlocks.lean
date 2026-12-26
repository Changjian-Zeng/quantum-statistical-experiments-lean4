import OrbitTensorSpectrum

noncomputable section
namespace LieMemory
open Matrix Module
variable {d m h : ℕ} {G : Submodule ℝ (Space d)} {P : Submodule ℂ (TensorVec d m)}

def tensorRestriction (keep : ∀ i : complexForm G, ∀ x ∈ P, tensorAction m i.val x ∈ P) :
    complexForm G →ₗ[ℂ] End ℂ P where
  toFun i := (tensorAction m i.val).restrict (keep i)
  map_add' i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorAction m (i.val + j.val) x.val =
      tensorAction m i.val x.val + tensorAction m j.val x.val
    rw [map_add,LinearMap.add_apply]
  map_smul' r i := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change tensorAction m (r • i.val) x.val = r • tensorAction m i.val x.val
    rw [map_smul,LinearMap.smul_apply]

theorem restriction_represents (cl : ClosedUnderAction G)
    (keep : ∀ i : complexForm G, ∀ x ∈ P, tensorAction m i.val x ∈ P) :
    represents cl (tensorRestriction keep) := by
  intro i j
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (tensor_commutator (m := m) i.val j.val) x.val

theorem tensor_block_dimension (X : Fin h → Space d) (a : Fin h) :
    let G := hull (generators X a)
    ∃ t : ℕ, 0 < t ∧ ∀ (m : ℕ) (P : Submodule ℂ (TensorVec d m)), P ≠ ⊥ →
      ∀ keep : ∀ i : complexForm G, ∀ x ∈ P, tensorAction m i.val x ∈ P,
      (∀ U : Submodule ℂ P, (∀ i : complexForm G, ∀ x ∈ U,
        (tensorAction m i.val).restrict (keep i) x ∈ U) → U = ⊥ ∨ U = ⊤) →
      finrank ℂ P ≤ t ^ exponent X a * (m + 1) ^ exponent X a := by
  let G := hull (generators X a)
  obtain ⟨Z,_,bd⟩ := representation_dimension X a
  obtain ⟨t,ht,b⟩ := bd (2 * rowMajorant Z.val)
  refine ⟨t,ht,?_⟩
  intro m P hp keep irr
  let z : complexForm G := ⟨Z.val,real_part_mem Z.property⟩
  have hh : Z.val.IsHermitian := generated_hermitian X a Z.property
  obtain ⟨lo,hi,hb,wd,top⟩ := restricted_spectrum hh hp (keep z)
  exact b m P (tensorRestriction keep) lo hi (restriction_represents (hull_closed _) keep)
    irr hb wd top

end LieMemory
