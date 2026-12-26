import LayerAtom

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms RayForms
set_option maxHeartbeats 1200000

theorem pure_bilinear {D : Type} [Fintype D] [DecidableEq D]
    (u v : D → ℂ) (A : Sq D) (n : ℕ) :
    star (pureCoord n u) ⬝ᵥ (symAct A n *ᵥ pureCoord n v) = (star u ⬝ᵥ (A *ᵥ v))^n := by
  have act : tensorPowerMat A n *ᵥ (fun w => ∏ j, v (w j)) =
      fun w => ∏ j, (A *ᵥ v) (w j) := by
    funext w
    simp only [Matrix.mulVec, dotProduct, tensorPowerMat_apply, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (κ := fun _ : Fin n => D)
      (fun i j => A (w i) j * v j)).symm
  rw [symAct_tensor, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, pure_expand, pure_expand, act, dotProduct, dotProduct, Fintype.sum_pow]
  simp only [Pi.star_apply, Complex.star_def, map_prod, Finset.prod_mul_distrib]

end NearForms
#print axioms NearForms.pure_bilinear
