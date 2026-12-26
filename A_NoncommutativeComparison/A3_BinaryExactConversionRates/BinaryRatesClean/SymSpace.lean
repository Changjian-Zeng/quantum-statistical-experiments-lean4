import SphereWordSymbol

noncomputable section

namespace SphereCalculus

open Matrix SphereMoments CircleLimits CongruentForms

def symSpace (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :
    Submodule ℝ ((Fin m → D) → ℂ) where
  carrier := {j | symmetricWord D m j}
  zero_mem' := ⟨0, (mulVec_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, (mulVec_add _ _ _).symm⟩
  smul_mem' := by
    rintro a _ ⟨v, rfl⟩
    refine ⟨(a : ℂ) • v, ?_⟩
    rw [mulVec_smul, Complex.coe_smul]

def symEval (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :
    ↥(symSpace D m) →ₗ[ℝ] FieldSpace D where
  toFun j := wordEval m j.val
  map_add' := by
    intro j k
    ext z : 1
    change star (j.val + k.val) ⬝ᵥ wordVector z m =
      star j.val ⬝ᵥ wordVector z m + star k.val ⬝ᵥ wordVector z m
    rw [star_add, add_dotProduct]
  map_smul' := by
    intro a j
    ext z : 1
    change star (a • j.val) ⬝ᵥ wordVector z m = a • (star j.val ⬝ᵥ wordVector z m)
    rw [star_smul, star_trivial, smul_dotProduct]

end SphereCalculus

#print axioms SphereCalculus.symSpace
#print axioms SphereCalculus.symEval
