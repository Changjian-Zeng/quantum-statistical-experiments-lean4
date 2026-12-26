import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

def wpow (β : Type) [Fintype β] {D E : Type} (T : Matrix D E ℂ) :
    Matrix (β → D) (β → E) ℂ :=
  Matrix.of fun x y => ∏ b, T (x b) (y b)

theorem wpow_mul (β : Type) [Fintype β] [DecidableEq β] {D E F : Type}
    [Fintype E] (A : Matrix D E ℂ) (B : Matrix E F ℂ) :
    wpow β (A * B) = wpow β A * wpow β B := by
  ext x y : 1
  simp only [wpow, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun b t => A (x b) t * B t (y b))

theorem wpow_star (β : Type) [Fintype β] {D E : Type} (T : Matrix D E ℂ) :
    (wpow β T)ᴴ = wpow β Tᴴ := by
  ext x y : 1
  simp only [wpow, Matrix.of_apply, conjTranspose_apply, RCLike.star_def, map_prod]

theorem wpow_one (β : Type) [Fintype β] [DecidableEq β] (D : Type) [DecidableEq D] :
    wpow β (1 : Sq D) = 1 := by
  ext x y : 1
  by_cases eq : x = y
  · subst y
    simp [wpow]
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp eq
    rw [Matrix.one_apply_ne eq, wpow, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (Matrix.one_apply_ne hb)

end ExteriorPowers

#print axioms ExteriorPowers.wpow
#print axioms ExteriorPowers.wpow_mul
#print axioms ExteriorPowers.wpow_star
#print axioms ExteriorPowers.wpow_one
